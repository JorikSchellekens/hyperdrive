// hyperdrive registry: theme toggle, copy buttons, catalog filters. No tracking.
(function () {
  var root = document.documentElement;

  var toggle = document.getElementById("theme");
  if (toggle) {
    toggle.addEventListener("click", function () {
      var next = root.dataset.theme === "dark" ? "light" : "dark";
      root.dataset.theme = next;
      try { localStorage.setItem("theme", next); } catch (e) {}
      toggle.setAttribute("aria-pressed", String(next === "dark"));
    });
    toggle.setAttribute("aria-pressed", String(root.dataset.theme === "dark"));
  }

  function flashDone(el, ms) {
    el.setAttribute("data-done", "");
    clearTimeout(el._dt);
    el._dt = setTimeout(function () { el.removeAttribute("data-done"); }, ms || 1200);
  }
  function copyText(text, el, ms) {
    if (navigator.clipboard && navigator.clipboard.writeText) {
      navigator.clipboard.writeText(text).then(function () { flashDone(el, ms); }, function () {});
    }
  }
  function canonicalUrl(raw) {
    var link = document.querySelector('link[rel="canonical"]');
    var base = (link && link.getAttribute("href")) || (location.origin + location.pathname);
    if (!raw) return base;
    try { return new URL(raw, base).href; } catch (e) { return base; }
  }

  document.addEventListener("click", function (e) {
    var b = e.target.closest && e.target.closest("button.copy");
    if (b) {
      copyText(b.dataset.copy, b, 1200);
      return;
    }
    var sb = e.target.closest && e.target.closest("button.share");
    if (sb) {
      var url = canonicalUrl(sb.dataset.shareUrl);
      var title = sb.dataset.shareTitle || document.title;
      if (navigator.share) {
        navigator.share({ title: title, url: url }).catch(function (err) {
          if (err && err.name === "AbortError") return;
          copyText(url, sb, 1600);
        });
      } else {
        copyText(url, sb, 1600);
      }
      return;
    }
    var a = e.target.closest && e.target.closest('a.anchor, .diag td.pri a[href^="#"]');
    if (a) {
      var href = a.getAttribute("href");
      if (href && href.charAt(0) === "#") {
        copyText(canonicalUrl(href), a, 1400);
      }
    }
  });

  // Header search: Ethereum address, Starknet address, EVM alias, name or
  // protocol. The index (/search.json) loads on first focus.
  var gq = document.getElementById("gq");
  var gres = document.getElementById("gres");
  var gform = gq && gq.form;
  var gopen = document.querySelector(".gopen");
  var index = null;
  var sel = -1;
  function loadIndex() {
    if (index) return index;
    index = fetch("/search.json").then(function (r) { return r.json(); }).catch(function () { return []; });
    return index;
  }
  function hexNorm(s) {
    s = (s || "").toLowerCase();
    if (!/^0x[0-9a-f]+$/.test(s)) return null;
    s = s.slice(2).replace(/^0+/, "");
    return s;
  }
  function esc(s) {
    return String(s == null ? "" : s).replace(/[&<>"]/g, function (c) { return { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]; });
  }
  function shortA(a) { return a && a.length > 14 ? a.slice(0, 6) + "…" + a.slice(-4) : a; }
  function search(rows, q) {
    var t = q.trim().toLowerCase();
    if (!t) return [];
    var hx = hexNorm(t);
    var out = [];
    rows.forEach(function (r) {
      var why = null, score = 0;
      if (hx !== null && hx.length >= 3) {
        [["e", "Ethereum address"], ["sn", "Starknet address"], ["a", "EVM alias on Starknet"]].forEach(function (f) {
          var v = hexNorm(r[f[0]]);
          if (v === null || why) return;
          if (v === hx) { why = f[1] + " " + shortA(r[f[0]]); score = 3; }
          else if (v.indexOf(hx) === 0 || (r[f[0]] || "").toLowerCase().indexOf(t) >= 0) { why = f[1] + " " + shortA(r[f[0]]); score = 2; }
        });
      } else {
        var name = (r.n || "").toLowerCase(), proto = (r.p || "").toLowerCase();
        if (name.indexOf(t) === 0) score = 3;
        else if (name.indexOf(t) >= 0) score = 2;
        else if (proto.indexOf(t) >= 0 || (r.s || "").indexOf(t) >= 0 || (r.k || "") === t || (r.q || "").indexOf(t) >= 0) score = 1;
        if (score) why = r.p || "";
        // Apps (rows with a url) rank above the contracts they use.
        if (score && r.u) score += 10;
      }
      if (score) out.push({ r: r, why: why, score: score });
    });
    out.sort(function (a, b) { return b.score - a.score || (a.r.n || "").localeCompare(b.r.n || ""); });
    return out.slice(0, 8);
  }
  function show(list, q) {
    sel = list.length ? 0 : -1;
    if (!q.trim()) { gres.hidden = true; gq.setAttribute("aria-expanded", "false"); return; }
    var hx = hexNorm(q.trim());
    gres.innerHTML = list.length ? list.map(function (m, i) {
      var mono = ((m.r.p || m.r.n || "").match(/[A-Za-z0-9]/) || ["?"])[0].toUpperCase();
      var logo = m.r.l ? '<span class="logo"><img src="' + esc(m.r.l) + '" alt="" width="96" height="96" decoding="async"></span>'
        : '<span class="logo mg" aria-hidden="true">' + esc(mono) + "</span>";
      var href = m.r.u || "/contracts/" + m.r.s + "/";
      var badge = m.r.u ? '<span class="badge app">app</span>' : '<span class="badge ' + esc(m.r.st) + '">' + esc(m.r.st) + "</span>";
      return '<a role="option" id="gr' + i + '" href="' + esc(href) + '"' + (i === 0 ? ' aria-selected="true"' : "") + ">" +
        logo + "<b>" + esc(m.r.n) + "</b>" + badge + "<small>" + esc(m.why) + "</small></a>";
    }).join("") : "<p>" + (hx !== null && hx.length >= 38 ? "No contract in the registry has this address." : "No contracts match.") + "</p>";
    gres.hidden = false;
    gq.setAttribute("aria-expanded", "true");
  }
  function pick(i) {
    var opts = gres.querySelectorAll("a[role=option]");
    if (!opts.length) return;
    sel = (i + opts.length) % opts.length;
    opts.forEach(function (o, j) { o.setAttribute("aria-selected", String(j === sel)); });
    gq.setAttribute("aria-activedescendant", "gr" + sel);
  }
  if (gq) {
    var last = [];
    var run = function () {
      var q = gq.value;
      loadIndex().then(function (rows) { if (gq.value === q) { last = search(rows, q); show(last, q); } });
    };
    gq.addEventListener("focus", loadIndex);
    gq.addEventListener("input", run);
    gq.addEventListener("keydown", function (e) {
      if (e.key === "ArrowDown") { e.preventDefault(); pick(sel + 1); }
      else if (e.key === "ArrowUp") { e.preventDefault(); pick(sel - 1); }
      else if (e.key === "Escape") { gres.hidden = true; gq.blur(); if (gform) gform.classList.remove("open"); }
    });
    gform.addEventListener("submit", function (e) {
      var opts = gres.querySelectorAll("a[role=option]");
      if (opts.length && sel >= 0) { e.preventDefault(); location.href = opts[sel].getAttribute("href"); }
    });
    document.addEventListener("click", function (e) {
      if (!gform.contains(e.target) && e.target !== gopen && !(gopen && gopen.contains(e.target))) {
        gres.hidden = true;
        gform.classList.remove("open");
      }
    });
    if (gopen) gopen.addEventListener("click", function () { gform.classList.add("open"); gq.focus(); });
    document.addEventListener("keydown", function (e) {
      var a = document.activeElement;
      var typing = a && (a.tagName === "INPUT" || a.tagName === "TEXTAREA" || a.tagName === "SELECT" || a.isContentEditable);
      if (e.key === "/" && !typing && !document.getElementById("catalog")) {
        e.preventDefault();
        if (gopen && getComputedStyle(gopen).display !== "none") gform.classList.add("open");
        gq.focus();
      }
    });
  }

  // Network switch (build.py net_switch): a menu button. Enter, Space or
  // ArrowDown opens it on the checked network, ArrowUp on the last row;
  // arrows, Home and End move; Escape, Tab, a click outside or picking the
  // current network close it and focus returns to the button. Disabled rows
  // ("Coming soon") take focus but do nothing. Wide screens: a popover under
  // the button; phones: the bottom sheet of the wallet menu (style.css).
  var netbtn = document.getElementById("netbtn");
  var netpop = document.getElementById("netpop");
  if (netbtn && netpop) {
    var items = function () { return Array.prototype.slice.call(netpop.querySelectorAll("[role^=menuitem]")); };
    var place = function () {
      var r = netbtn.getBoundingClientRect();
      netpop.style.setProperty("--nt", Math.round(r.bottom + 8) + "px");
      netpop.style.setProperty("--nr", Math.max(8, Math.round(document.documentElement.clientWidth - r.right)) + "px");
    };
    var netOpen = function (which) {
      place();
      netpop.hidden = false;
      netbtn.setAttribute("aria-expanded", "true");
      var its = items();
      var cur = netpop.querySelector("[aria-checked=true]") || its[0];
      (which === "last" ? its[its.length - 1] : cur).focus();
    };
    var netClose = function (refocus) {
      if (netpop.hidden) return;
      netpop.hidden = true;
      netbtn.setAttribute("aria-expanded", "false");
      if (refocus) netbtn.focus();
    };
    netbtn.addEventListener("click", function () { netpop.hidden ? netOpen() : netClose(true); });
    netbtn.addEventListener("keydown", function (e) {
      if (e.key === "ArrowDown" || e.key === "ArrowUp") { e.preventDefault(); netOpen(e.key === "ArrowUp" ? "last" : null); }
    });
    netpop.addEventListener("keydown", function (e) {
      var its = items();
      var i = its.indexOf(document.activeElement);
      var go = function (j) { e.preventDefault(); its[(j + its.length) % its.length].focus(); };
      if (e.key === "ArrowDown") go(i + 1);
      else if (e.key === "ArrowUp") go(i - 1);
      else if (e.key === "Home") go(0);
      else if (e.key === "End") go(its.length - 1);
      else if (e.key === "Escape" || e.key === "Tab") { e.preventDefault(); netClose(true); }
      else if ((e.key === "Enter" || e.key === " ") && i >= 0) { e.preventDefault(); its[i].click(); }
    });
    netpop.addEventListener("click", function (e) {
      var it = e.target.closest && e.target.closest("[role^=menuitem]");
      if (!it || it.tagName === "A") return;
      if (it.getAttribute("aria-disabled") === "true") return;
      netClose(true);
    });
    document.addEventListener("click", function (e) {
      if (!netpop.contains(e.target) && !netbtn.contains(e.target)) netClose(false);
    });
    window.addEventListener("resize", function () { if (!netpop.hidden) place(); });
    window.addEventListener("scroll", function () { if (!netpop.hidden) place(); }, { passive: true });
  }

  // Interactive CLI output tabs (home and /developers/).
  document.querySelectorAll("[data-dterm]").forEach(function (box) {
    var tabs = Array.prototype.slice.call(box.querySelectorAll('[role="tab"]'));
    function activate(tab) {
      tabs.forEach(function (t) {
        var on = t === tab;
        t.setAttribute("aria-selected", String(on));
        var panel = document.getElementById(t.getAttribute("aria-controls"));
        if (panel) panel.hidden = !on;
      });
    }
    tabs.forEach(function (t, i) {
      t.addEventListener("click", function () { activate(t); });
      t.addEventListener("keydown", function (e) {
        if (e.key === "ArrowRight" || e.key === "ArrowLeft") {
          e.preventDefault();
          var next = tabs[(i + (e.key === "ArrowRight" ? 1 : -1) + tabs.length) % tabs.length];
          activate(next);
          next.focus();
        }
      });
    });
  });

  var cat = document.getElementById("catalog");
  if (!cat) return;
  var rows = Array.prototype.slice.call(cat.querySelectorAll("tbody tr[data-search]"));
  var q = document.getElementById("q");
  var status = document.getElementById("status");
  var chips = Array.prototype.slice.call(document.querySelectorAll(".chip[data-kind]"));
  var count = document.getElementById("count");
  var empty = document.getElementById("empty");
  var params = new URLSearchParams(location.search);
  var kind = params.get("kind") || "";
  if (params.get("q")) q.value = params.get("q");
  if (params.get("status")) status.value = params.get("status");

  function apply() {
    var term = q.value.trim().toLowerCase();
    var st = status.value;
    var n = 0;
    rows.forEach(function (r) {
      var show = (!term || r.dataset.search.indexOf(term) >= 0) &&
        (!kind || r.dataset.kind === kind) && (!st || r.dataset.status === st);
      r.hidden = !show;
      if (show) n++;
    });
    chips.forEach(function (c) { c.setAttribute("aria-pressed", String(c.dataset.kind === kind)); });
    count.textContent = n + (n === 1 ? " contract" : " contracts");
    empty.hidden = n !== 0;
    var p = new URLSearchParams();
    if (term) p.set("q", term);
    if (kind) p.set("kind", kind);
    if (st) p.set("status", st);
    var s = p.toString();
    history.replaceState(null, "", s ? "?" + s : location.pathname);
  }
  chips.forEach(function (c) {
    c.addEventListener("click", function () { kind = c.dataset.kind; apply(); });
  });
  q.addEventListener("input", apply);
  status.addEventListener("change", apply);
  document.addEventListener("keydown", function (e) {
    var a = document.activeElement;
    if (e.key === "/" && !(a && (a.tagName === "INPUT" || a.tagName === "SELECT"))) { e.preventDefault(); q.focus(); }
  });
  apply();
})();
