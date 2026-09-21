(function () {
  "use strict";

  const COLORS = ["#f5677c", "#36b8c7", "#e8a23a", "#8b7cf6", "#55b889", "#e57f4f", "#5f8ee4", "#d462b7"];
  const BLACK_KEYS = new Set([1, 3, 6, 8, 10]);
  const $ = id => document.getElementById(id);
  const els = {
    songSelect: $("songSelect"), songMeta: $("songMeta"), viewSwitcher: $("viewSwitcher"), viewTitle: $("viewTitle"),
    noteSummary: $("noteSummary"), rollShell: $("rollShell"), timelineScroll: $("timelineScroll"), pianoRoll: $("pianoRoll"),
    keyboardCanvas: $("keyboardCanvas"), emptyState: $("emptyState"), legend: $("legend"), trackList: $("trackList"),
    resetMixer: $("resetMixer"), zoomRange: $("zoomRange"), playButton: $("playButton"), playIcon: $("playIcon"),
    stopButton: $("stopButton"), seekRange: $("seekRange"), currentTime: $("currentTime"), totalTime: $("totalTime"),
    speedSelect: $("speedSelect"), setAButton: $("setAButton"), setBButton: $("setBButton"), loopButton: $("loopButton"),
    loopReadout: $("loopReadout"), masterVolume: $("masterVolume"), importButton: $("importButton"), importDialog: $("importDialog"),
    importForm: $("importForm"), importTitle: $("importTitle"), combinedFile: $("combinedFile"), partFiles: $("partFiles"),
    importError: $("importError"), cancelImport: $("cancelImport"), xmlDialog: $("xmlDialog"), xmlForm: $("xmlForm"),
    xmlDialogTitle: $("xmlDialogTitle"), xmlSummary: $("xmlSummary"), splitStrategy: $("splitStrategy"), mappingList: $("mappingList"),
    xmlError: $("xmlError"), cancelXml: $("cancelXml"), helpButton: $("helpButton"), helpDialog: $("helpDialog"),
    closeHelp: $("closeHelp"), toast: $("toast")
  };

  const state = {
    songs: [], songIndex: 0, viewIndex: 0, parsedViews: [], currentView: null,
    isPlaying: false, currentTime: 0, speed: 1, zoom: 44, loopA: null, loopB: null, loopEnabled: false,
    audio: null, master: null, playStartedAt: 0, playFrom: 0, nextNoteIndex: 0, scheduler: null, raf: null,
    voices: new Set(), trackState: [], minNote: 36, maxNote: 84, draggingSeek: false, lastAutoScroll: 0,
    auditionNote: null, keyboardNote: 60, pendingXml: null
  };

  function bytesFromBase64(base64) {
    const raw = atob(base64);
    const bytes = new Uint8Array(raw.length);
    for (let i = 0; i < raw.length; i++) bytes[i] = raw.charCodeAt(i);
    return bytes.buffer;
  }

  function readVar(view, cursor) {
    let value = 0, byte;
    do { byte = view.getUint8(cursor.pos++); value = (value << 7) | (byte & 0x7f); } while (byte & 0x80);
    return value;
  }

  function readText(view, start, length) {
    const bytes = new Uint8Array(view.buffer, view.byteOffset + start, length);
    try { return new TextDecoder("utf-8").decode(bytes).replace(/\0/g, "").trim(); }
    catch (_) { return Array.from(bytes).map(b => String.fromCharCode(b)).join("").trim(); }
  }

  function parseMidi(buffer, sourceName) {
    const view = new DataView(buffer);
    if (view.byteLength < 14 || readText(view, 0, 4) !== "MThd") throw new Error(`${sourceName} 不是有效的 MIDI 文件`);
    const format = view.getUint16(8), trackCount = view.getUint16(10), division = view.getUint16(12);
    if (division & 0x8000) throw new Error("暂不支持 SMPTE 时间格式的 MIDI");
    let offset = 8 + view.getUint32(4), parsedTracks = [], tempos = [{ tick: 0, mpqn: 500000 }], signatures = [];

    for (let trackNo = 0; trackNo < trackCount && offset + 8 <= view.byteLength; trackNo++) {
      const chunkType = readText(view, offset, 4), chunkLength = view.getUint32(offset + 4), end = offset + 8 + chunkLength;
      offset += 8;
      if (chunkType !== "MTrk" || end > view.byteLength) { offset = end; continue; }
      let cursor = { pos: offset }, tick = 0, running = 0, trackName = "", instrument = "", channelPrograms = {}, events = [];
      while (cursor.pos < end) {
        tick += readVar(view, cursor);
        let status = view.getUint8(cursor.pos++);
        if (status < 0x80) { cursor.pos--; status = running; }
        else if (status < 0xf0) running = status;
        if (status === 0xff) {
          const type = view.getUint8(cursor.pos++), len = readVar(view, cursor), dataStart = cursor.pos;
          if (type === 0x03) trackName = readText(view, dataStart, len);
          else if (type === 0x04) instrument = readText(view, dataStart, len);
          else if (type === 0x51 && len === 3) tempos.push({ tick, mpqn: (view.getUint8(dataStart) << 16) | (view.getUint8(dataStart + 1) << 8) | view.getUint8(dataStart + 2) });
          else if (type === 0x58 && len >= 2) signatures.push({ tick, numerator: view.getUint8(dataStart), denominator: 2 ** view.getUint8(dataStart + 1) });
          cursor.pos += len;
          if (type === 0x2f) break;
          continue;
        }
        if (status === 0xf0 || status === 0xf7) { cursor.pos += readVar(view, cursor); continue; }
        const type = status & 0xf0, channel = status & 0x0f;
        if (type === 0xc0 || type === 0xd0) {
          const a = view.getUint8(cursor.pos++);
          if (type === 0xc0) channelPrograms[channel] = a;
          continue;
        }
        const a = view.getUint8(cursor.pos++), b = view.getUint8(cursor.pos++);
        if (type === 0x90 && b > 0) events.push({ kind: "on", tick, note: a, velocity: b, channel });
        else if (type === 0x80 || (type === 0x90 && b === 0)) events.push({ kind: "off", tick, note: a, velocity: b, channel });
      }
      parsedTracks.push({ name: trackName || instrument || `轨道 ${trackNo + 1}`, instrument, channelPrograms, events, index: trackNo });
      offset = end;
    }

    const tempoMap = [...tempos].sort((a, b) => a.tick - b.tick).filter((item, i, arr) => i === 0 || item.tick !== arr[i - 1].tick || item.mpqn !== arr[i - 1].mpqn);
    let elapsed = 0;
    tempoMap[0].seconds = 0;
    for (let i = 1; i < tempoMap.length; i++) {
      elapsed += ((tempoMap[i].tick - tempoMap[i - 1].tick) * tempoMap[i - 1].mpqn) / (division * 1000000);
      tempoMap[i].seconds = elapsed;
    }
    function tickToSeconds(tick) {
      let lo = 0, hi = tempoMap.length - 1;
      while (lo < hi) { const mid = Math.ceil((lo + hi) / 2); if (tempoMap[mid].tick <= tick) lo = mid; else hi = mid - 1; }
      const t = tempoMap[lo];
      return t.seconds + ((tick - t.tick) * t.mpqn) / (division * 1000000);
    }

    let notes = [], maxTick = 0;
    parsedTracks.forEach((track, displayIndex) => {
      const active = new Map();
      track.events.forEach(event => {
        maxTick = Math.max(maxTick, event.tick);
        const key = `${event.channel}:${event.note}`;
        if (event.kind === "on") {
          if (!active.has(key)) active.set(key, []);
          active.get(key).push(event);
        } else {
          const queue = active.get(key);
          if (!queue || !queue.length) return;
          const start = queue.shift(), startSec = tickToSeconds(start.tick), endSec = tickToSeconds(Math.max(event.tick, start.tick + 1));
          notes.push({ note: start.note, velocity: start.velocity, channel: start.channel, track: displayIndex, start: startSec, duration: Math.max(.035, endSec - startSec) });
        }
      });
    });
    notes.sort((a, b) => a.start - b.start || a.note - b.note);
    const duration = Math.max(tickToSeconds(maxTick), ...notes.map(n => n.start + n.duration), 0);
    return { format, division, tempos: tempoMap, signatures, tracks: parsedTracks, notes, duration, sourceName };
  }

  function makeView(source, buffer) {
    const midi = parseMidi(buffer, source.name);
    const nonEmptyTracks = midi.tracks.map((track, oldIndex) => ({ track, oldIndex, count: midi.notes.filter(n => n.track === oldIndex).length })).filter(x => x.count > 0);
    const indexMap = new Map(nonEmptyTracks.map((x, i) => [x.oldIndex, i]));
    midi.notes = midi.notes.filter(n => indexMap.has(n.track)).map(n => ({ ...n, track: indexMap.get(n.track) }));
    midi.tracks = nonEmptyTracks.map((x, i) => ({ ...x.track, index: i, noteCount: x.count }));
    midi.label = source.label;
    return midi;
  }

  function builtInSongs() {
    return (window.BUILTIN_SONGS || []).map(song => ({
      ...song,
      sources: song.sources.map(source => ({ ...source, buffer: bytesFromBase64(source.base64) }))
    }));
  }

  function openDb() {
    return new Promise((resolve, reject) => {
      const request = indexedDB.open("midi-study-board", 1);
      request.onupgradeneeded = () => request.result.createObjectStore("songs", { keyPath: "id" });
      request.onsuccess = () => resolve(request.result);
      request.onerror = () => reject(request.error);
    });
  }

  async function loadSavedSongs() {
    try {
      const db = await openDb();
      return await new Promise((resolve, reject) => {
        const request = db.transaction("songs", "readonly").objectStore("songs").getAll();
        request.onsuccess = () => resolve(request.result || []);
        request.onerror = () => reject(request.error);
      });
    } catch (_) { return []; }
  }

  async function saveSong(song) {
    const db = await openDb();
    await new Promise((resolve, reject) => {
      const request = db.transaction("songs", "readwrite").objectStore("songs").put(song);
      request.onsuccess = () => resolve(); request.onerror = () => reject(request.error);
    });
  }

  function formatTime(seconds) {
    if (!Number.isFinite(seconds)) return "0:00";
    const value = Math.max(0, Math.round(seconds));
    return `${Math.floor(value / 60)}:${String(value % 60).padStart(2, "0")}`;
  }

  function noteName(note) {
    const names = ["C", "C♯", "D", "E♭", "E", "F", "F♯", "G", "A♭", "A", "B♭", "B"];
    return `${names[note % 12]}${Math.floor(note / 12) - 1}`;
  }

  function showToast(message) {
    els.toast.textContent = message; els.toast.classList.add("show");
    clearTimeout(showToast.timer); showToast.timer = setTimeout(() => els.toast.classList.remove("show"), 2400);
  }

  function populateSongSelect() {
    els.songSelect.innerHTML = state.songs.map((song, i) => `<option value="${i}">${escapeHtml(song.title)}</option>`).join("");
    els.songSelect.value = String(state.songIndex);
  }

  function escapeHtml(value) {
    return String(value).replace(/[&<>"']/g, char => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[char]));
  }

  function loadSong(index, preferredView = 0) {
    stopPlayback(false);
    state.songIndex = Number(index); state.viewIndex = preferredView; state.currentTime = 0; state.loopA = null; state.loopB = null; state.loopEnabled = false;
    const song = state.songs[state.songIndex];
    try { state.parsedViews = song.sources.map(source => makeView(source, source.buffer.slice(0))); }
    catch (error) { showToast(error.message); state.parsedViews = []; return; }
    els.songSelect.value = String(state.songIndex);
    els.viewSwitcher.innerHTML = state.parsedViews.map((view, i) => `<button class="view-tab" type="button" role="tab" aria-selected="${i === state.viewIndex}" data-view="${i}">${escapeHtml(view.label)}</button>`).join("");
    els.songMeta.textContent = `${state.parsedViews.length} 个版本 · ${formatTime(Math.max(...state.parsedViews.map(v => v.duration)))} · 数据仅在浏览器中处理`;
    updateLoopUi(); selectView(state.viewIndex);
  }

  function selectView(index) {
    stopPlayback(false);
    state.viewIndex = Number(index); state.currentView = state.parsedViews[state.viewIndex]; state.currentTime = 0;
    if (!state.currentView) return;
    state.trackState = state.currentView.tracks.map(() => ({ muted: false, solo: false, volume: .82 }));
    document.querySelectorAll(".view-tab").forEach((button, i) => button.setAttribute("aria-selected", String(i === state.viewIndex)));
    const notes = state.currentView.notes;
    state.minNote = notes.length ? Math.max(0, Math.min(...notes.map(n => n.note)) - 2) : 36;
    state.maxNote = notes.length ? Math.min(127, Math.max(...notes.map(n => n.note)) + 2) : 84;
    if (state.maxNote - state.minNote < 24) { const pad = Math.ceil((24 - (state.maxNote - state.minNote)) / 2); state.minNote = Math.max(0, state.minNote - pad); state.maxNote = Math.min(127, state.maxNote + pad); }
    state.keyboardNote = Math.max(state.minNote, Math.min(state.maxNote, state.keyboardNote)); state.auditionNote = null;
    els.viewTitle.textContent = state.currentView.label;
    els.noteSummary.textContent = `${notes.length.toLocaleString()} 个音符 · ${state.currentView.tracks.length} 个有效轨道`;
    els.seekRange.max = String(state.currentView.duration || 1); els.seekRange.value = "0";
    els.currentTime.textContent = "0:00"; els.totalTime.textContent = formatTime(state.currentView.duration);
    renderMixer(); renderLegend(); resizeAndDraw();
    els.timelineScroll.scrollLeft = 0; els.emptyState.hidden = notes.length > 0;
  }

  function renderLegend() {
    els.legend.innerHTML = state.currentView.tracks.map((track, i) => `<span class="legend-item"><i class="legend-dot" style="background:${COLORS[i % COLORS.length]}"></i>${escapeHtml(track.name)}</span>`).join("");
  }

  function renderMixer() {
    els.trackList.innerHTML = state.currentView.tracks.map((track, i) => {
      const trackState = state.trackState[i];
      return `<div class="track-row ${trackState.muted ? "is-muted" : ""}" data-track-row="${i}">
        <div class="track-head"><i class="track-swatch" style="background:${COLORS[i % COLORS.length]}"></i><span class="track-name" title="${escapeHtml(track.name)}">${escapeHtml(track.name)}</span><span class="track-count">${track.noteCount}</span>
        <div class="track-actions"><button class="tiny-button ${trackState.solo ? "active" : ""}" type="button" data-solo="${i}" aria-label="独奏 ${escapeHtml(track.name)}">S</button><button class="tiny-button ${trackState.muted ? "active" : ""}" type="button" data-mute="${i}" aria-label="静音 ${escapeHtml(track.name)}">M</button></div></div>
        <input class="track-volume" data-volume="${i}" type="range" min="0" max="1" step="0.01" value="${trackState.volume}" aria-label="${escapeHtml(track.name)} 音量" />
      </div>`;
    }).join("");
  }

  function isTrackAudible(trackIndex) {
    const hasSolo = state.trackState.some(t => t.solo);
    const track = state.trackState[trackIndex];
    return track && !track.muted && (!hasSolo || track.solo);
  }

  function ensureAudio() {
    if (!state.audio) {
      state.audio = new (window.AudioContext || window.webkitAudioContext)();
      state.master = state.audio.createGain();
      state.master.gain.value = Number(els.masterVolume.value);
      state.master.connect(state.audio.destination);
    }
    if (state.audio.state === "suspended") state.audio.resume();
  }

  function synthNote(note, velocity, when, duration, trackIndex) {
    if (!isTrackAudible(trackIndex) || when < state.audio.currentTime - .03) return;
    const frequency = 440 * (2 ** ((note - 69) / 12)), gain = state.audio.createGain(), filter = state.audio.createBiquadFilter();
    const trackVolume = state.trackState[trackIndex]?.volume ?? .8;
    gain.gain.setValueAtTime(.0001, when);
    gain.gain.exponentialRampToValueAtTime(Math.max(.0001, (velocity / 127) * .22 * trackVolume), when + .008);
    gain.gain.exponentialRampToValueAtTime(Math.max(.0001, (velocity / 127) * .075 * trackVolume), when + Math.min(.34, duration * .45));
    gain.gain.exponentialRampToValueAtTime(.0001, when + duration + .55);
    filter.type = "lowpass"; filter.frequency.setValueAtTime(Math.min(5800, 1500 + frequency * 4), when); filter.Q.value = .7;
    gain.connect(filter); filter.connect(state.master);
    const oscillators = [["triangle", 1, .72], ["sine", 2, .16], ["sine", 3, .07]].map(([type, ratio, amount]) => {
      const osc = state.audio.createOscillator(), partial = state.audio.createGain();
      osc.type = type; osc.frequency.setValueAtTime(frequency * ratio, when); partial.gain.value = amount;
      osc.connect(partial); partial.connect(gain); osc.start(when); osc.stop(when + duration + .65); return osc;
    });
    const voice = { oscillators, gain };
    state.voices.add(voice);
    oscillators[0].onended = () => state.voices.delete(voice);
  }

  function auditionKey(note) {
    ensureAudio();
    const when = state.audio.currentTime, frequency = 440 * (2 ** ((note - 69) / 12));
    const gain = state.audio.createGain(), filter = state.audio.createBiquadFilter();
    gain.gain.setValueAtTime(.0001, when);
    gain.gain.exponentialRampToValueAtTime(.19, when + .008);
    gain.gain.exponentialRampToValueAtTime(.055, when + .32);
    gain.gain.exponentialRampToValueAtTime(.0001, when + 1.05);
    filter.type = "lowpass"; filter.frequency.value = Math.min(6200, 1700 + frequency * 4); filter.Q.value = .65;
    gain.connect(filter); filter.connect(state.master);
    const oscillators = [["triangle", 1, .78], ["sine", 2, .15], ["sine", 3, .06]].map(([type, ratio, amount]) => {
      const osc = state.audio.createOscillator(), partial = state.audio.createGain();
      osc.type = type; osc.frequency.value = frequency * ratio; partial.gain.value = amount;
      osc.connect(partial); partial.connect(gain); osc.start(when); osc.stop(when + 1.1); return osc;
    });
    const voice = { oscillators, gain }; state.voices.add(voice); oscillators[0].onended = () => state.voices.delete(voice);
    state.keyboardNote = note; state.auditionNote = note; drawKeyboard();
    clearTimeout(auditionKey.timer);
    auditionKey.timer = setTimeout(() => { if (state.auditionNote === note) { state.auditionNote = null; drawKeyboard(); } }, 430);
    const hz = frequency < 1000 ? frequency.toFixed(1) : Math.round(frequency);
    showToast(`${noteName(note)} · ${hz} Hz`);
  }

  function keyboardNoteAt(clientY) {
    const rect = els.keyboardCanvas.getBoundingClientRect(), height = rect.height || 1;
    const rowH = height / (state.maxNote - state.minNote + 1);
    return Math.max(state.minNote, Math.min(state.maxNote, state.maxNote - Math.floor((clientY - rect.top) / rowH)));
  }

  function stopVoices() {
    state.voices.forEach(voice => voice.oscillators.forEach(osc => { try { osc.stop(); } catch (_) {} }));
    state.voices.clear();
  }

  function findNextNoteIndex(time) {
    const notes = state.currentView.notes; let lo = 0, hi = notes.length;
    while (lo < hi) { const mid = (lo + hi) >> 1; if (notes[mid].start < time - .01) lo = mid + 1; else hi = mid; }
    return lo;
  }

  function playbackTime() {
    if (!state.isPlaying || !state.audio) return state.currentTime;
    return state.playFrom + (state.audio.currentTime - state.playStartedAt) * state.speed;
  }

  function scheduleAhead() {
    if (!state.isPlaying || !state.currentView) return;
    const nowSong = playbackTime(), horizonSong = nowSong + .24 * state.speed, notes = state.currentView.notes;
    while (state.nextNoteIndex < notes.length && notes[state.nextNoteIndex].start <= horizonSong) {
      const note = notes[state.nextNoteIndex++];
      if (note.start >= nowSong - .025) {
        const when = state.audio.currentTime + Math.max(0, (note.start - nowSong) / state.speed);
        synthNote(note.note, note.velocity, when, note.duration / state.speed, note.track);
      }
    }
  }

  function startPlayback() {
    if (!state.currentView?.notes.length) return;
    ensureAudio();
    if (state.currentTime >= state.currentView.duration - .03) state.currentTime = 0;
    state.playFrom = state.currentTime; state.playStartedAt = state.audio.currentTime; state.nextNoteIndex = findNextNoteIndex(state.currentTime); state.isPlaying = true;
    els.playIcon.textContent = "Ⅱ"; els.playButton.setAttribute("aria-label", "暂停");
    scheduleAhead(); state.scheduler = setInterval(scheduleAhead, 35); state.raf = requestAnimationFrame(animationLoop);
  }

  function pausePlayback() {
    if (!state.isPlaying) return;
    state.currentTime = Math.min(playbackTime(), state.currentView.duration); state.isPlaying = false;
    clearInterval(state.scheduler); cancelAnimationFrame(state.raf); stopVoices();
    els.playIcon.textContent = "▶"; els.playButton.setAttribute("aria-label", "播放"); updateTransport(); drawRoll();
  }

  function stopPlayback(reset = true) {
    if (state.isPlaying) pausePlayback();
    clearInterval(state.scheduler); cancelAnimationFrame(state.raf); stopVoices();
    state.isPlaying = false; if (reset) state.currentTime = 0;
    els.playIcon.textContent = "▶"; els.playButton.setAttribute("aria-label", "播放"); updateTransport();
  }

  function seekTo(time, keepPlaying = state.isPlaying) {
    const duration = state.currentView?.duration || 0;
    const target = Math.max(0, Math.min(Number(time) || 0, duration));
    if (state.isPlaying) pausePlayback();
    state.currentTime = target; updateTransport(); drawRoll();
    if (keepPlaying) startPlayback();
  }

  function animationLoop() {
    if (!state.isPlaying) return;
    let time = playbackTime();
    if (state.loopEnabled && state.loopA != null && state.loopB != null && time >= state.loopB) { seekTo(state.loopA, true); return; }
    if (time >= state.currentView.duration) { state.currentTime = state.currentView.duration; stopPlayback(false); return; }
    state.currentTime = time; updateTransport(); drawRoll(); autoScrollToPlayhead(); state.raf = requestAnimationFrame(animationLoop);
  }

  function updateTransport() {
    if (!state.currentView) return;
    els.seekRange.value = String(state.currentTime); els.currentTime.textContent = formatTime(state.currentTime);
  }

  function updateLoopUi() {
    const valid = state.loopA != null && state.loopB != null && state.loopB > state.loopA;
    els.loopButton.disabled = !valid; els.loopButton.setAttribute("aria-pressed", String(state.loopEnabled));
    els.loopButton.textContent = state.loopEnabled ? "循环开启" : "循环关闭";
    els.loopReadout.textContent = valid ? `${formatTime(state.loopA)} — ${formatTime(state.loopB)}` : "未设置循环";
  }

  function resizeAndDraw() {
    if (!state.currentView) return;
    const height = els.rollShell.clientHeight || 480, width = Math.max(els.timelineScroll.clientWidth || 600, Math.ceil(state.currentView.duration * state.zoom) + 40);
    const dpr = Math.min(window.devicePixelRatio || 1, 1.5);
    [els.pianoRoll, els.keyboardCanvas].forEach(canvas => { canvas.height = Math.round(height * dpr); canvas.style.height = `${height}px`; });
    els.pianoRoll.width = Math.round(width * dpr); els.pianoRoll.style.width = `${width}px`;
    els.keyboardCanvas.width = Math.round(70 * dpr);
    drawKeyboard(dpr, height); drawRoll(dpr, width, height);
  }

  function drawKeyboard(dpr = Math.min(window.devicePixelRatio || 1, 1.5), height = els.rollShell.clientHeight || 480) {
    const canvas = els.keyboardCanvas, ctx = canvas.getContext("2d"); ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    const width = canvas.width / dpr, rowH = height / (state.maxNote - state.minNote + 1); ctx.clearRect(0, 0, width, height); ctx.fillStyle = "#f4f5f7"; ctx.fillRect(0,0,width,height);
    for (let note = state.minNote; note <= state.maxNote; note++) {
      const y = height - (note - state.minNote + 1) * rowH, black = BLACK_KEYS.has(note % 12);
      const active = note === state.auditionNote;
      ctx.fillStyle = active ? "#f5677c" : (black ? "#202735" : "#f8fafc"); ctx.fillRect(0, y, black ? width * .68 : width, rowH + .5);
      ctx.strokeStyle = black ? "#151b28" : "#d9dee7"; ctx.strokeRect(0, y, black ? width * .68 : width, rowH);
      if (note % 12 === 0 && rowH >= 8) { ctx.fillStyle = active || black ? "white" : "#6b7280"; ctx.font = "10px system-ui"; ctx.textAlign = "right"; ctx.fillText(noteName(note), width - 5, y + rowH - 2); }
    }
  }

  function drawRoll(dpr = Math.min(window.devicePixelRatio || 1, 1.5), width = els.pianoRoll.width / dpr, height = els.rollShell.clientHeight || 480) {
    if (!state.currentView) return;
    const canvas = els.pianoRoll, ctx = canvas.getContext("2d"); ctx.setTransform(dpr, 0, 0, dpr, 0, 0); ctx.clearRect(0,0,width,height); ctx.fillStyle = "#151b28"; ctx.fillRect(0,0,width,height);
    const rowH = height / (state.maxNote - state.minNote + 1), px = state.zoom;
    for (let note = state.minNote; note <= state.maxNote; note++) {
      const y = height - (note - state.minNote + 1) * rowH;
      ctx.fillStyle = BLACK_KEYS.has(note % 12) ? "rgba(2,6,23,.22)" : "rgba(255,255,255,.012)"; ctx.fillRect(0,y,width,rowH);
      ctx.strokeStyle = note % 12 === 0 ? "rgba(255,255,255,.12)" : "rgba(255,255,255,.035)"; ctx.beginPath(); ctx.moveTo(0,y); ctx.lineTo(width,y); ctx.stroke();
    }
    const bpm = state.currentView.tempos[0]?.mpqn ? 60000000 / state.currentView.tempos[0].mpqn : 120, beatSeconds = 60 / bpm;
    for (let t = 0; t <= state.currentView.duration; t += beatSeconds) {
      const x = t * px, major = Math.round(t / beatSeconds) % 4 === 0; ctx.strokeStyle = major ? "rgba(255,255,255,.16)" : "rgba(255,255,255,.06)"; ctx.lineWidth = major ? 1.2 : 1; ctx.beginPath(); ctx.moveTo(x,0); ctx.lineTo(x,height); ctx.stroke();
      if (major && x > 5) { ctx.fillStyle = "rgba(255,255,255,.42)"; ctx.font = "10px system-ui"; ctx.fillText(formatTime(t), x + 5, 13); }
    }
    if (state.loopA != null && state.loopB != null) { ctx.fillStyle = "rgba(54,184,199,.09)"; ctx.fillRect(state.loopA*px,0,(state.loopB-state.loopA)*px,height); }
    const current = state.currentTime;
    state.currentView.notes.forEach(note => {
      if (!isTrackAudible(note.track) && state.trackState.length) return;
      const x = note.start * px, y = height - (note.note - state.minNote + 1) * rowH + 1;
      const active = current >= note.start && current <= note.start + note.duration;
      ctx.fillStyle = COLORS[note.track % COLORS.length]; ctx.globalAlpha = active ? 1 : .82;
      roundRect(ctx, x + 1, y, Math.max(3, note.duration * px - 2), Math.max(2, rowH - 2), Math.min(3, rowH / 3)); ctx.fill();
      if (active) { ctx.strokeStyle = "white"; ctx.lineWidth = 1.3; ctx.stroke(); }
    });
    ctx.globalAlpha = 1;
    const playX = current * px; ctx.strokeStyle = "#ffffff"; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.moveTo(playX,0); ctx.lineTo(playX,height); ctx.stroke();
    ctx.fillStyle = "#ffffff"; ctx.beginPath(); ctx.moveTo(playX-5,0); ctx.lineTo(playX+5,0); ctx.lineTo(playX,8); ctx.fill();
  }

  function roundRect(ctx, x, y, width, height, radius) {
    const r = Math.max(0, Math.min(radius, width / 2, height / 2)); ctx.beginPath(); ctx.moveTo(x+r,y); ctx.arcTo(x+width,y,x+width,y+height,r); ctx.arcTo(x+width,y+height,x,y+height,r); ctx.arcTo(x,y+height,x,y,r); ctx.arcTo(x,y,x+width,y,r); ctx.closePath();
  }

  function autoScrollToPlayhead() {
    const scroller = els.timelineScroll, x = state.currentTime * state.zoom, left = scroller.scrollLeft, right = left + scroller.clientWidth;
    if (x > right - 90 || x < left + 20) scroller.scrollLeft = Math.max(0, x - scroller.clientWidth * .28);
  }

  function directChildren(element, name) {
    return [...(element?.children || [])].filter(child => child.localName === name);
  }

  function firstDirect(element, name) {
    return directChildren(element, name)[0] || null;
  }

  function firstDescendant(element, name) {
    return [...(element?.getElementsByTagName("*") || [])].find(child => child.localName === name) || null;
  }

  function xmlText(element, name, fallback = "") {
    const target = name ? firstDescendant(element, name) : element;
    return target?.textContent?.trim() || fallback;
  }

  function parseMusicXml(xmlTextValue, fallbackTitle) {
    const safeXml = xmlTextValue.replace(/<!DOCTYPE[\s\S]*?>/i, "");
    const doc = new DOMParser().parseFromString(safeXml, "application/xml");
    const parseError = [...doc.getElementsByTagName("*")].find(node => node.localName === "parsererror");
    if (parseError) throw new Error("MusicXML 内容无法解析，请检查文件是否完整");
    const root = doc.documentElement;
    if (root.localName !== "score-partwise") throw new Error("目前支持常见的 score-partwise MusicXML");
    const title = xmlText(root, "work-title") || xmlText(root, "movement-title") || fallbackTitle || "导入的乐谱";
    const partNames = new Map();
    const partList = firstDirect(root, "part-list");
    directChildren(partList, "score-part").forEach((part, index) => partNames.set(part.getAttribute("id"), xmlText(part, "part-name", `声部 ${index + 1}`)));
    const notes = [], tempos = [{ beat: 0, bpm: 120 }], signatures = [], partInfo = [];

    directChildren(root, "part").forEach((part, partIndex) => {
      const partId = part.getAttribute("id") || `P${partIndex + 1}`, partName = partNames.get(partId) || `声部 ${partIndex + 1}`;
      let position = 0, divisions = 1, transpose = 0, velocity = 82;
      const ties = new Map(), usedStaves = new Set(), usedVoices = new Set();
      directChildren(part, "measure").forEach(measure => {
        const measureStart = position; let cursor = measureStart, maxCursor = measureStart, lastChordStart = measureStart;
        for (const item of measure.children) {
          if (item.localName === "attributes") {
            const nextDivisions = Number(xmlText(item, "divisions")); if (nextDivisions > 0) divisions = nextDivisions;
            const chromatic = Number(xmlText(item, "chromatic")); if (Number.isFinite(chromatic)) transpose = chromatic;
            const time = firstDescendant(item, "time");
            if (time) {
              const beats = Number(xmlText(time, "beats")), beatType = Number(xmlText(time, "beat-type"));
              if (beats > 0 && beatType > 0) signatures.push({ beat: measureStart, numerator: beats, denominator: beatType });
            }
          } else if (item.localName === "direction") {
            const offset = Number(xmlText(item, "offset")) || 0, atBeat = cursor + offset / divisions;
            const sound = firstDescendant(item, "sound"), soundTempo = Number(sound?.getAttribute("tempo"));
            const metronomeTempo = Number(xmlText(item, "per-minute"));
            const bpm = soundTempo > 0 ? soundTempo : metronomeTempo;
            if (bpm > 0) tempos.push({ beat: Math.max(0, atBeat), bpm });
            const dynamics = Number(sound?.getAttribute("dynamics")); if (dynamics > 0) velocity = Math.max(20, Math.min(127, Math.round(dynamics * 1.1)));
          } else if (item.localName === "backup" || item.localName === "forward") {
            const duration = (Number(xmlText(item, "duration")) || 0) / divisions;
            cursor += item.localName === "backup" ? -duration : duration; cursor = Math.max(measureStart, cursor); maxCursor = Math.max(maxCursor, cursor);
          } else if (item.localName === "note") {
            const chord = !!firstDirect(item, "chord"), grace = !!firstDirect(item, "grace");
            const rawDuration = Number(xmlText(item, "duration")) || 0, duration = grace ? Math.max(.08, rawDuration / divisions || .125) : rawDuration / divisions;
            const startBeat = chord ? lastChordStart : cursor;
            if (!chord) lastChordStart = startBeat;
            const voice = xmlText(item, "voice", "1"), staff = xmlText(item, "staff", "1"); usedVoices.add(voice); usedStaves.add(staff);
            const pitch = firstDirect(item, "pitch"), rest = !!firstDirect(item, "rest");
            if (!rest && pitch) {
              const stepMap = { C: 0, D: 2, E: 4, F: 5, G: 7, A: 9, B: 11 };
              const step = xmlText(pitch, "step", "C"), alter = Number(xmlText(pitch, "alter")) || 0, octave = Number(xmlText(pitch, "octave"));
              const midiNote = Math.max(0, Math.min(127, (octave + 1) * 12 + (stepMap[step] ?? 0) + alter + transpose));
              const tieTypes = directChildren(item, "tie").map(tie => tie.getAttribute("type"));
              const tieKey = `${staff}:${voice}:${midiNote}`, previous = ties.get(tieKey);
              if (tieTypes.includes("stop") && previous) {
                previous.durationBeats = Math.max(previous.durationBeats, startBeat + duration - previous.startBeat);
                if (!tieTypes.includes("start")) ties.delete(tieKey);
              } else {
                const note = { startBeat, durationBeats: Math.max(.035, duration), note: midiNote, velocity, partId, partName, staff, voice };
                notes.push(note); if (tieTypes.includes("start")) ties.set(tieKey, note);
              }
            }
            if (!chord && !grace) cursor += duration;
            maxCursor = Math.max(maxCursor, cursor, startBeat + duration);
          }
        }
        position = Math.max(position, maxCursor);
      });
      partInfo.push({ id: partId, name: partName, staves: [...usedStaves], voices: [...usedVoices] });
    });
    if (!notes.length) throw new Error("这份 MusicXML 中没有识别到可播放音符");
    notes.sort((a, b) => a.startBeat - b.startBeat || a.note - b.note);
    const uniqueTempos = [...new Map(tempos.sort((a,b) => a.beat-b.beat).map(item => [`${item.beat}`, item])).values()];
    const uniqueSignatures = [...new Map(signatures.sort((a,b) => a.beat-b.beat).map(item => [`${item.beat}`, item])).values()];
    return { title, notes, tempos: uniqueTempos, signatures: uniqueSignatures, parts: partInfo, durationBeats: Math.max(...notes.map(note => note.startBeat + note.durationBeats)) };
  }

  function groupsForStrategy(model, requested) {
    let strategy = requested;
    if (strategy === "auto") {
      if (model.parts.length > 1) strategy = "part";
      else if (new Set(model.notes.map(note => `${note.partId}:${note.staff}`)).size > 1) strategy = "staff";
      else strategy = "voice";
    }
    const groups = new Map();
    model.notes.forEach(note => {
      let key, label;
      if (strategy === "part") { key = note.partId; label = note.partName; }
      else if (strategy === "staff") { key = `${note.partId}:staff:${note.staff}`; label = model.parts.length === 1 ? `谱表 ${note.staff}` : `${note.partName} · 谱表 ${note.staff}`; }
      else { key = `${note.partId}:voice:${note.voice}`; label = model.parts.length === 1 ? `Voice ${note.voice}` : `${note.partName} · Voice ${note.voice}`; }
      if (!groups.has(key)) groups.set(key, { key, label, notes: [] }); groups.get(key).notes.push(note);
    });
    return { strategy, groups: [...groups.values()].sort((a,b) => a.label.localeCompare(b.label, "zh-CN", { numeric: true })) };
  }

  function writeVlq(value) {
    let buffer = value & 0x7f, bytes = [];
    while ((value >>= 7)) { buffer <<= 8; buffer |= (value & 0x7f) | 0x80; }
    while (true) { bytes.push(buffer & 0xff); if (buffer & 0x80) buffer >>= 8; else break; }
    return bytes;
  }

  function int32Bytes(value) { return [(value >>> 24)&255, (value >>> 16)&255, (value >>> 8)&255, value&255]; }
  function int16Bytes(value) { return [(value >>> 8)&255, value&255]; }
  function textBytes(value) { return [...new TextEncoder().encode(value)]; }

  function midiTrackChunk(events) {
    events.sort((a,b) => a.tick-b.tick || a.order-b.order);
    let data = [], lastTick = 0;
    events.forEach(event => { data.push(...writeVlq(Math.max(0, event.tick-lastTick)), ...event.bytes); lastTick = event.tick; });
    data.push(0, 0xff, 0x2f, 0);
    return [...textBytes("MTrk"), ...int32Bytes(data.length), ...data];
  }

  function buildMidiFromGroups(model, groups) {
    const ppq = 480, chunks = [];
    const tempoEvents = [{ tick: 0, order: 0, bytes: [0xff,0x03,5,...textBytes("Tempo")] }];
    model.tempos.forEach(tempo => { const mpqn = Math.max(1, Math.round(60000000 / tempo.bpm)); tempoEvents.push({ tick: Math.round(tempo.beat*ppq), order: 1, bytes: [0xff,0x51,3,(mpqn>>16)&255,(mpqn>>8)&255,mpqn&255] }); });
    model.signatures.forEach(sig => { const power = Math.round(Math.log2(sig.denominator)); tempoEvents.push({ tick: Math.round(sig.beat*ppq), order: 2, bytes: [0xff,0x58,4,sig.numerator,power,24,8] }); });
    chunks.push(midiTrackChunk(tempoEvents));
    groups.forEach((group, index) => {
      const channel = index % 16 === 9 ? (index + 1) % 16 : index % 16, name = textBytes(group.label).slice(0, 120);
      const events = [{ tick: 0, order: 0, bytes: [0xff,0x03,name.length,...name] }, { tick: 0, order: 1, bytes: [0xc0|channel,0] }];
      group.notes.forEach(note => {
        const start = Math.max(0, Math.round(note.startBeat*ppq)), end = Math.max(start+1, Math.round((note.startBeat+note.durationBeats)*ppq));
        events.push({ tick: start, order: 3, bytes: [0x90|channel,note.note,note.velocity] }, { tick: end, order: 2, bytes: [0x80|channel,note.note,0] });
      });
      chunks.push(midiTrackChunk(events));
    });
    const header = [...textBytes("MThd"),0,0,0,6,...int16Bytes(1),...int16Bytes(chunks.length),...int16Bytes(ppq)];
    return new Uint8Array([...header,...chunks.flat()]).buffer;
  }

  async function unzipMxl(buffer) {
    const bytes = new Uint8Array(buffer), view = new DataView(buffer); let eocd = -1;
    for (let i = Math.max(0, bytes.length - 65557); i <= bytes.length - 22; i++) if (view.getUint32(i, true) === 0x06054b50) eocd = i;
    if (eocd < 0) throw new Error("MXL 压缩包结构无效");
    const entriesCount = view.getUint16(eocd + 10, true); if (entriesCount > 1000) throw new Error("MXL 文件包含过多项目");
    let offset = view.getUint32(eocd + 16, true), entries = [];
    for (let i = 0; i < entriesCount; i++) {
      if (view.getUint32(offset, true) !== 0x02014b50) throw new Error("MXL 目录损坏");
      const method = view.getUint16(offset+10,true), compressedSize = view.getUint32(offset+20,true), uncompressedSize = view.getUint32(offset+24,true);
      const nameLength = view.getUint16(offset+28,true), extraLength = view.getUint16(offset+30,true), commentLength = view.getUint16(offset+32,true), localOffset = view.getUint32(offset+42,true);
      const name = new TextDecoder().decode(bytes.slice(offset+46, offset+46+nameLength));
      entries.push({ name, method, compressedSize, uncompressedSize, localOffset }); offset += 46+nameLength+extraLength+commentLength;
    }
    let wanted = entries.find(entry => /(^|\/)container\.xml$/i.test(entry.name));
    async function extract(entry) {
      if (!entry || entry.uncompressedSize > 20*1024*1024) throw new Error("MXL 内文件过大");
      const start = entry.localOffset, nameLen = view.getUint16(start+26,true), extraLen = view.getUint16(start+28,true), dataStart = start+30+nameLen+extraLen;
      const compressed = bytes.slice(dataStart, dataStart+entry.compressedSize);
      if (entry.method === 0) return compressed;
      if (entry.method !== 8 || typeof DecompressionStream === "undefined") throw new Error("此浏览器无法解压该 MXL；请导出为 .musicxml 或 .xml");
      try { const stream = new Blob([compressed]).stream().pipeThrough(new DecompressionStream("deflate-raw")); return new Uint8Array(await new Response(stream).arrayBuffer()); }
      catch (_) { throw new Error("MXL 解压失败；请尝试导出未压缩的 MusicXML"); }
    }
    let scorePath = "";
    if (wanted) {
      const containerText = new TextDecoder().decode(await extract(wanted));
      const container = new DOMParser().parseFromString(containerText, "application/xml");
      const rootfile = [...container.getElementsByTagName("*")].find(node => node.localName === "rootfile"); scorePath = rootfile?.getAttribute("full-path") || "";
    }
    wanted = entries.find(entry => entry.name === scorePath) || entries.find(entry => /\.(musicxml|xml)$/i.test(entry.name) && !/container\.xml$/i.test(entry.name));
    if (!wanted) throw new Error("MXL 中没有找到 MusicXML 主文件");
    return new TextDecoder("utf-8").decode(await extract(wanted));
  }

  async function readMusicXmlFile(file) {
    const ext = file.name.split(".").pop().toLowerCase();
    if (ext === "mxl") return unzipMxl(await file.arrayBuffer());
    return file.text();
  }

  function renderXmlMapping() {
    const pending = state.pendingXml; if (!pending) return;
    const result = groupsForStrategy(pending.model, els.splitStrategy.value); pending.strategy = result.strategy; pending.groups = result.groups;
    els.mappingList.innerHTML = result.groups.map((group,index) => `<label class="mapping-row"><input type="checkbox" data-group-check="${index}" checked /><input type="text" data-group-name="${index}" value="${escapeHtml(group.label)}" aria-label="分轨名称" /><span class="mapping-count">${group.notes.length} 个音符</span></label>`).join("");
  }

  async function prepareMusicXml(file, titleValue) {
    const text = await readMusicXmlFile(file), model = parseMusicXml(text, file.name.replace(/\.(xml|musicxml|mxl)$/i,""));
    state.pendingXml = { model, title: titleValue || model.title, fileName: file.name, groups: [], strategy: "auto" };
    els.xmlDialogTitle.textContent = state.pendingXml.title;
    els.xmlSummary.innerHTML = `<div class="summary-stat"><strong>${model.notes.length.toLocaleString()}</strong><span>音符</span></div><div class="summary-stat"><strong>${model.parts.length}</strong><span>乐谱 Part</span></div><div class="summary-stat"><strong>${Math.ceil(model.durationBeats)}</strong><span>四分音符拍数</span></div>`;
    els.splitStrategy.value = "auto"; renderXmlMapping(); els.importDialog.close(); els.xmlDialog.showModal();
  }

  async function confirmMusicXml(event) {
    event.preventDefault(); els.xmlError.hidden = true;
    try {
      const pending = state.pendingXml, allGroups = pending.groups;
      const selected = allGroups.map((group,index) => ({ group, index })).filter(({index}) => els.mappingList.querySelector(`[data-group-check="${index}"]`)?.checked).map(({group,index}) => ({ ...group, label: els.mappingList.querySelector(`[data-group-name="${index}"]`)?.value.trim() || group.label }));
      if (!selected.length) throw new Error("请至少保留一个分轨版本");
      const combinedBuffer = buildMidiFromGroups(pending.model, allGroups);
      const sources = [{ label: "合奏", name: `${pending.title}_combined.mid`, buffer: combinedBuffer }, ...selected.map(group => ({ label: group.label, name: `${pending.title}_${group.label}.mid`, buffer: buildMidiFromGroups(pending.model, [group]) }))];
      sources.forEach(source => parseMidi(source.buffer.slice(0), source.name));
      const song = { id: `xml-${Date.now()}`, title: pending.title, sources, imported: true, convertedFrom: pending.fileName };
      let persisted = true; try { await saveSong(song); } catch (_) { persisted = false; }
      state.songs.push(song); populateSongSelect(); loadSong(state.songs.length-1); els.xmlDialog.close(); els.importForm.reset(); state.pendingXml = null;
      showToast(persisted ? "MusicXML 已转换并保存" : "MusicXML 已转换，本次打开期间可用");
    } catch (error) { els.xmlError.textContent = error.message || "MusicXML 转换失败"; els.xmlError.hidden = false; }
  }

  async function handleImport(event) {
    event.preventDefault(); els.importError.hidden = true;
    const combined = els.combinedFile.files[0], parts = [...els.partFiles.files];
    if (!combined) return;
    try {
      const extension = combined.name.split(".").pop().toLowerCase();
      if (["xml", "musicxml", "mxl"].includes(extension)) {
        await prepareMusicXml(combined, els.importTitle.value.trim());
        return;
      }
      const sources = [{ label: "合奏", name: combined.name, buffer: await combined.arrayBuffer() }];
      for (let i = 0; i < parts.length; i++) sources.push({ label: cleanPartName(parts[i].name, i), name: parts[i].name, buffer: await parts[i].arrayBuffer() });
      sources.forEach(source => parseMidi(source.buffer.slice(0), source.name));
      const song = { id: `local-${Date.now()}`, title: els.importTitle.value.trim(), sources, imported: true };
      let persisted = true;
      try { await saveSong(song); } catch (_) { persisted = false; }
      state.songs.push(song); populateSongSelect(); loadSong(state.songs.length - 1); els.importDialog.close(); els.importForm.reset();
      showToast(persisted ? "歌曲已保存到这台设备" : "歌曲已导入，本次打开期间可用");
    } catch (error) { els.importError.textContent = error.message || "导入失败，请检查 MIDI 文件。"; els.importError.hidden = false; }
  }

  function cleanPartName(filename, index) {
    const base = filename.replace(/\.(mid|midi)$/i, "").replace(/[_-]+/g, " ").trim();
    return base || `声部 ${index + 1}`;
  }

  function wireEvents() {
    els.songSelect.addEventListener("change", e => loadSong(e.target.value));
    els.viewSwitcher.addEventListener("click", e => { const button = e.target.closest("[data-view]"); if (button) selectView(button.dataset.view); });
    els.playButton.addEventListener("click", () => state.isPlaying ? pausePlayback() : startPlayback());
    els.stopButton.addEventListener("click", () => stopPlayback(true));
    els.seekRange.addEventListener("input", e => { state.draggingSeek = true; if (state.isPlaying) pausePlayback(); state.currentTime = Number(e.target.value); updateTransport(); drawRoll(); });
    els.seekRange.addEventListener("change", () => { state.draggingSeek = false; });
    els.speedSelect.addEventListener("change", e => { const wasPlaying = state.isPlaying; if (wasPlaying) pausePlayback(); state.speed = Number(e.target.value); if (wasPlaying) startPlayback(); });
    els.masterVolume.addEventListener("input", e => { if (state.master) state.master.gain.value = Number(e.target.value); });
    els.zoomRange.addEventListener("input", e => { const centerTime = (els.timelineScroll.scrollLeft + els.timelineScroll.clientWidth / 2) / state.zoom; state.zoom = Number(e.target.value); resizeAndDraw(); els.timelineScroll.scrollLeft = Math.max(0, centerTime * state.zoom - els.timelineScroll.clientWidth / 2); });
    els.pianoRoll.addEventListener("pointerdown", e => { const rect = els.pianoRoll.getBoundingClientRect(); seekTo(((e.clientX - rect.left) / rect.width * els.pianoRoll.clientWidth) / state.zoom); });
    els.setAButton.addEventListener("click", () => { state.loopA = state.currentTime; if (state.loopB != null && state.loopB <= state.loopA) state.loopB = null; updateLoopUi(); drawRoll(); });
    els.setBButton.addEventListener("click", () => { if (state.loopA == null) state.loopA = 0; state.loopB = Math.max(state.loopA + .1, state.currentTime); updateLoopUi(); drawRoll(); });
    els.loopButton.addEventListener("click", () => { if (state.loopA == null || state.loopB == null) return; state.loopEnabled = !state.loopEnabled; updateLoopUi(); });
    els.trackList.addEventListener("click", e => {
      const mute = e.target.closest("[data-mute]"), solo = e.target.closest("[data-solo]");
      if (!mute && !solo) return; const index = Number((mute || solo).dataset[mute ? "mute" : "solo"]); state.trackState[index][mute ? "muted" : "solo"] = !state.trackState[index][mute ? "muted" : "solo"]; renderMixer(); drawRoll();
    });
    els.trackList.addEventListener("input", e => { if (e.target.matches("[data-volume]")) state.trackState[Number(e.target.dataset.volume)].volume = Number(e.target.value); });
    els.resetMixer.addEventListener("click", () => { state.trackState.forEach(t => Object.assign(t, { muted: false, solo: false, volume: .82 })); renderMixer(); drawRoll(); });
    els.keyboardCanvas.addEventListener("pointerdown", e => { e.preventDefault(); els.keyboardCanvas.setPointerCapture?.(e.pointerId); auditionKey(keyboardNoteAt(e.clientY)); });
    els.keyboardCanvas.addEventListener("pointermove", e => { if (e.buttons || e.pointerType === "touch") { const note = keyboardNoteAt(e.clientY); if (note !== state.keyboardNote) auditionKey(note); } });
    els.keyboardCanvas.addEventListener("keydown", e => {
      if (e.key === "ArrowUp" || e.key === "ArrowDown") { e.preventDefault(); state.keyboardNote = Math.max(state.minNote, Math.min(state.maxNote, state.keyboardNote + (e.key === "ArrowUp" ? 1 : -1))); state.auditionNote = state.keyboardNote; drawKeyboard(); showToast(noteName(state.keyboardNote)); }
      else if (e.code === "Space" || e.key === "Enter") { e.preventDefault(); auditionKey(state.keyboardNote); }
    });
    els.importButton.addEventListener("click", () => els.importDialog.showModal()); els.cancelImport.addEventListener("click", () => els.importDialog.close()); els.importForm.addEventListener("submit", handleImport);
    els.splitStrategy.addEventListener("change", renderXmlMapping); els.cancelXml.addEventListener("click", () => { els.xmlDialog.close(); els.importDialog.showModal(); }); els.xmlForm.addEventListener("submit", confirmMusicXml);
    els.helpButton.addEventListener("click", () => els.helpDialog.showModal()); els.closeHelp.addEventListener("click", () => els.helpDialog.close());
    window.addEventListener("resize", debounce(resizeAndDraw, 120));
    document.addEventListener("keydown", e => {
      if (e.target.matches("input, select, button") || document.querySelector("dialog[open]")) return;
      if (e.code === "Space") { e.preventDefault(); state.isPlaying ? pausePlayback() : startPlayback(); }
      else if (e.key === "ArrowLeft") seekTo(state.currentTime - 5);
      else if (e.key === "ArrowRight") seekTo(state.currentTime + 5);
      else if (e.key === "Home") seekTo(0);
    });
  }

  function debounce(fn, ms) { let timer; return (...args) => { clearTimeout(timer); timer = setTimeout(() => fn(...args), ms); }; }

  function registerWebMcp() {
    const context = document.modelContext;
    if (!context?.registerTool) return;
    const tools = [
      { name: "read_midi_dashboard", title: "读取当前学习状态", description: "读取当前歌曲、版本、播放位置和总时长。", inputSchema: { type: "object", properties: {}, additionalProperties: false }, annotations: { readOnlyHint: true, untrustedContentHint: false }, execute: () => ({ song: state.songs[state.songIndex]?.title, view: state.currentView?.label, currentSeconds: state.currentTime, durationSeconds: state.currentView?.duration, playing: state.isPlaying }) },
      { name: "select_midi_view", title: "选择合奏或分轨", description: "按视图编号切换当前歌曲的合奏或分轨版本。", inputSchema: { type: "object", properties: { viewIndex: { type: "integer", minimum: 0 } }, required: ["viewIndex"], additionalProperties: false }, annotations: { readOnlyHint: false, untrustedContentHint: false }, execute: input => { if (!Number.isInteger(input?.viewIndex) || input.viewIndex < 0 || input.viewIndex >= state.parsedViews.length) throw new Error("视图编号无效"); selectView(input.viewIndex); return { selected: state.currentView.label }; } },
      { name: "seek_midi_playback", title: "定位播放位置", description: "把播放器定位到指定秒数。", inputSchema: { type: "object", properties: { seconds: { type: "number", minimum: 0 } }, required: ["seconds"], additionalProperties: false }, annotations: { readOnlyHint: false, untrustedContentHint: false }, execute: input => { if (!Number.isFinite(input?.seconds)) throw new Error("秒数无效"); seekTo(input.seconds, false); return { currentSeconds: state.currentTime }; } }
    ];
    tools.forEach(tool => { try { Promise.resolve(context.registerTool(tool)).catch(() => {}); } catch (_) {} });
  }

  async function init() {
    wireEvents();
    const saved = await loadSavedSongs(); state.songs = [...builtInSongs(), ...saved]; populateSongSelect();
    if (state.songs.length) loadSong(0); else els.songMeta.textContent = "请导入一首 MIDI 歌曲";
    if ("serviceWorker" in navigator && location.protocol.startsWith("http")) navigator.serviceWorker.register("./sw.js").catch(() => {});
    registerWebMcp();
  }

  init();
})();
