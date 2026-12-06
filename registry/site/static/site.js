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

  document.addEventListener("click", function (e) {
    var b = e.target.closest && e.target.closest("button.copy");
    if (!b) return;
    var text = b.dataset.copy;
    var done = function () {
      b.setAttribute("data-done", "");
      setTimeout(function () { b.removeAttribute("data-done"); }, 1200);
    };
    if (navigator.clipboard) navigator.clipboard.writeText(text).then(done, function () {});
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
    if (e.key === "/" && document.activeElement !== q) { e.preventDefault(); q.focus(); }
  });
  apply();
})();
