// Styles of the Uniswap v4 app, added once by mount(). They use the site's
// own variables (style.css) so light and dark themes follow the site; no
// fonts, colours or artwork from the original interface.

export const CSS = `
.uni-nav { display: flex; align-items: center; gap: 12px; flex-wrap: wrap; margin-top: 20px; }
.uni-nav .xtabs { margin-top: 0; flex: 1 1 auto; }
.uni-view { margin-top: 20px; min-height: 320px; }
.uni-center { max-width: 480px; margin: 0 auto; }
.uni-card { border: 1px solid var(--line); border-radius: 16px; background: var(--surface); padding: 10px; box-shadow: var(--shadow); }
.uni-cardhead { display: flex; align-items: center; justify-content: space-between; padding: 2px 6px 8px; }
.uni-cardhead h2 { font-size: 16px; margin: 0; }
.uni-box { background: var(--bg-2); border: 1px solid transparent; border-radius: 12px; padding: 12px 14px; }
.uni-box:focus-within { border-color: var(--line-2); }
.uni-box + .uni-box { margin-top: 4px; }
.uni-lbl { font-size: 13px; color: var(--text-3); }
.uni-row { display: flex; align-items: center; gap: 10px; min-width: 0; }
.uni-amt { flex: 1 1 auto; width: 0; min-width: 0; font: 500 30px var(--sans); letter-spacing: -.02em; border: 0; background: transparent; color: var(--text); outline: none; padding: 4px 0; font-variant-numeric: tabular-nums; }
.uni-amt::placeholder { color: var(--text-3); }
.uni-amt:focus-visible { outline: none; }
.uni-sub { display: flex; justify-content: space-between; align-items: center; gap: 8px; font-size: 12.5px; color: var(--text-3); min-height: 20px; }
.uni-sub .lnk { font-size: 12.5px; padding: 0; }
.uni-tok { display: inline-flex; align-items: center; gap: 6px; flex: 0 0 auto; height: 36px; border: 1px solid var(--line-2); border-radius: 999px; padding: 0 12px 0 4px; background: var(--surface); color: var(--text); font: 600 15px var(--sans); cursor: pointer; white-space: nowrap; }
.uni-tok:hover { border-color: var(--text-3); }
.uni-tok.empty { background: var(--text); color: var(--bg); border-color: var(--text); padding: 0 14px; }
.uni-tok .chev { color: var(--text-3); margin-left: 2px; }
.uni-tok.empty .chev { color: inherit; }
.uni-tag { font: 600 10.5px var(--sans); color: var(--text-3); border: 1px solid var(--line); border-radius: 5px; padding: 0 5px; margin-left: 4px; white-space: nowrap; }
.uni-flipwrap { position: relative; height: 4px; }
.uni-flip { position: absolute; left: 50%; top: -18px; transform: translateX(-50%); width: 38px; height: 38px; border-radius: 10px; border: 4px solid var(--surface); background: var(--bg-2); color: var(--text); cursor: pointer; font-size: 16px; display: grid; place-items: center; }
.uni-flip:hover { background: var(--line); }
.uni-cta { width: 100%; height: 50px; justify-content: center; font-size: 16px; border-radius: 12px; margin-top: 8px; cursor: pointer; font-family: inherit; }
.uni-cta:disabled { opacity: .55; cursor: not-allowed; }
.uni-cta.warn { background: var(--blocked); border-color: var(--blocked); color: #fff; }
.uni-quote { margin-top: 8px; padding: 4px 6px; font-size: 13px; }
.uni-quote summary { cursor: pointer; display: flex; justify-content: space-between; align-items: center; gap: 8px; list-style: none; padding: 6px 0; }
.uni-quote summary::-webkit-details-marker { display: none; }
.uni-quote summary::after { content: "Details"; color: var(--text-3); font-size: 12px; }
.uni-quote[open] summary::after { content: "Hide"; }
dl.uni-dl { display: grid; grid-template-columns: max-content minmax(0, 1fr); gap: 6px 12px; margin: 4px 0 2px; font-size: 13px; }
dl.uni-dl dt { color: var(--text-3); }
dl.uni-dl dd { margin: 0; text-align: right; font-variant-numeric: tabular-nums; overflow-wrap: anywhere; }
.uni-warn { color: var(--divergent); }
.uni-bad { color: var(--blocked); }
.uni-good { color: var(--exact); }
.uni-status { display: grid; gap: 8px; margin-top: 10px; }
.uni-status:empty { display: none; }
.uni-hint { margin-top: 10px; font-size: 13px; color: var(--text-2); text-align: center; }
.uni-side { margin-top: 20px; }
.uni-side .apanel { border: 1px solid var(--line); border-radius: var(--radius); background: var(--surface); padding: 14px 16px; margin-top: 0; }
.uni-side .apanel h2 { font-size: 15px; }
.uni-gear { display: inline-flex; align-items: center; gap: 6px; background: none; border: 1px solid transparent; border-radius: 8px; color: var(--text-2); cursor: pointer; font: 13px var(--sans); padding: 5px 7px; }
.uni-gear:hover, .uni-gear[aria-expanded="true"] { border-color: var(--line-2); color: var(--text); }
.uni-settings { border: 1px solid var(--line); border-radius: 12px; background: var(--bg-2); padding: 12px 14px; margin: 0 2px 8px; font-size: 13px; display: grid; gap: 10px; }
.uni-settings[hidden] { display: none; }
.uni-seg { display: inline-flex; border: 1px solid var(--line-2); border-radius: 9px; overflow: hidden; }
.uni-seg button { border: 0; background: var(--surface); color: var(--text-2); font: 550 13px var(--sans); padding: 6px 12px; cursor: pointer; }
.uni-seg button + button { border-left: 1px solid var(--line-2); }
.uni-seg button[aria-pressed="true"] { background: var(--text); color: var(--bg); }
.uni-inline { display: flex; align-items: center; gap: 8px; flex-wrap: wrap; }
.uni-inline input { width: 84px; height: 32px; padding: 0 8px; border: 1px solid var(--line-2); border-radius: 8px; background: var(--bg); color: var(--text); font: inherit; }
dialog.uni-dlg { border: 1px solid var(--line); border-radius: 16px; background: var(--surface); color: var(--text); padding: 0; width: min(440px, calc(100vw - 24px)); max-height: min(640px, calc(100vh - 48px)); box-shadow: var(--shadow); }
dialog.uni-dlg::backdrop { background: rgba(8, 8, 29, .45); }
.uni-dlghead { display: flex; justify-content: space-between; align-items: center; padding: 14px 16px 10px; }
.uni-dlghead h2 { font-size: 16px; margin: 0; }
.uni-x { background: none; border: 0; color: var(--text-2); cursor: pointer; line-height: 0; padding: 6px; border-radius: 8px; display: inline-flex; }
.uni-x:hover { background: var(--bg-2); color: var(--text); }
.uni-dlgbody { padding: 0 16px 16px; display: grid; gap: 12px; }
.uni-search { width: 100%; height: 40px; padding: 0 12px; border: 1px solid var(--line-2); border-radius: 10px; background: var(--bg); color: var(--text); font: inherit; font-size: 14px; }
.uni-chips { display: flex; flex-wrap: wrap; gap: 6px; }
.uni-chip { display: inline-flex; align-items: center; gap: 6px; border: 1px solid var(--line-2); border-radius: 999px; padding: 3px 10px 3px 3px; background: var(--surface); color: var(--text); font: 550 13px var(--sans); cursor: pointer; }
.uni-chip:hover { border-color: var(--text-3); }
.uni-list { display: grid; max-height: 360px; overflow-y: auto; margin: 0 -16px; }
.uni-item { display: grid; grid-template-columns: auto minmax(0, 1fr) auto; gap: 10px; align-items: center; padding: 8px 16px; background: none; border: 0; text-align: left; color: var(--text); cursor: pointer; font: inherit; }
.uni-item:hover, .uni-item:focus-visible { background: var(--bg-2); }
.uni-item[disabled] { opacity: .45; cursor: default; }
.uni-item .nm { font-size: 12.5px; color: var(--text-3); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.uni-item .bal { font-size: 13.5px; font-variant-numeric: tabular-nums; text-align: right; }
.uni-review { display: grid; gap: 10px; }
.uni-review .big { font: 600 24px var(--sans); letter-spacing: -.02em; display: flex; align-items: center; justify-content: space-between; gap: 10px; }
.uni-head { display: flex; align-items: center; flex-wrap: wrap; gap: 10px 14px; }
.uni-head h2 { font-size: 22px; margin: 0; letter-spacing: -.01em; }
.uni-head .grow { flex: 1 1 auto; }
.uni-chiptag { font: 600 12px var(--sans); background: var(--neutral-bg); color: var(--neutral); border-radius: 6px; padding: 2px 7px; }
.uni-stats { display: grid; grid-template-columns: repeat(auto-fit, minmax(170px, 1fr)); gap: 1px; background: var(--surface); border: 1px solid var(--line); border-radius: var(--radius); overflow: hidden; margin-top: 16px; }
.uni-stats > div { background: var(--surface); padding: 12px 14px; min-width: 0; outline: 1px solid var(--line); }
.uni-stats .k { font-size: 12.5px; color: var(--text-3); }
.uni-stats .v { font-size: 17px; font-weight: 600; margin-top: 2px; font-variant-numeric: tabular-nums; overflow-wrap: anywhere; }
.uni-stats .v small { display: block; font-size: 12.5px; font-weight: 450; color: var(--text-2); }
.uni-sec { margin-top: 28px; }
.uni-sec > h3 { font-size: 15px; margin: 0 0 10px; }
.uni-subtabs { display: flex; gap: 6px; margin: 18px 0 12px; flex-wrap: wrap; }
.uni-subtabs a { padding: 6px 12px; border-radius: 9px; color: var(--text-2); font-weight: 550; font-size: 14px; }
.uni-subtabs a[aria-current="page"] { background: var(--bg-2); color: var(--text); }
.uni-subtabs a:hover { text-decoration: none; color: var(--text); }
.uni-table table { width: 100%; }
.uni-table td, .uni-table th { white-space: nowrap; }
.uni-table td.uni-wrap { white-space: normal; }
.uni-amts { display: inline-block; text-align: left; }
.uni-table + p { margin-top: 8px; }
.uni-table tr.clk { cursor: pointer; }
.uni-table tr.clk:hover td { background: var(--bg-2); }
.uni-cell { display: inline-flex; align-items: center; gap: 8px; }
.uni-loading { color: var(--text-3); font-size: 14px; padding: 24px 0; text-align: center; }
.uni-err { border: 1px solid var(--blocked); background: var(--blocked-bg); color: var(--blocked); border-radius: var(--radius); padding: 12px 14px; font-size: 13.5px; display: flex; flex-wrap: wrap; gap: 8px 12px; align-items: center; }
.uni-grid { display: grid; grid-template-columns: minmax(0, 1.6fr) minmax(0, 1fr); gap: 20px; align-items: start; }
.uni-panel { border: 1px solid var(--line); border-radius: var(--radius); background: var(--surface); padding: 16px 18px; min-width: 0; }
.uni-panel + .uni-panel { margin-top: 16px; }
.uni-panel h3 { font-size: 15px; margin: 0 0 10px; }
.uni-chart { position: relative; }
.uni-chart svg { display: block; width: 100%; height: 200px; overflow: visible; }
.uni-chart .grid { stroke: var(--line); stroke-width: 1; }
.uni-chart svg { color: var(--brand); }
.uni-chart .ln { fill: none; stroke: var(--brand); stroke-width: 2; stroke-linejoin: round; stroke-linecap: round; }
.uni-chart .ax { fill: var(--text-3); font: 12px var(--sans); }
.uni-chart .hair { stroke: var(--text-3); stroke-width: 1; stroke-dasharray: 3 3; }
.uni-chart .dot { fill: var(--brand); stroke: var(--surface); stroke-width: 2; }
.uni-tip { position: absolute; pointer-events: none; background: var(--surface); border: 1px solid var(--line-2); border-radius: 8px; padding: 6px 9px; font-size: 12.5px; box-shadow: var(--shadow); white-space: nowrap; transform: translate(-50%, -110%); }
.uni-tip[hidden] { display: none; }
.uni-poscards { display: grid; gap: 12px; }
.uni-pos { display: grid; grid-template-columns: minmax(0, 1fr) 190px 190px; gap: 10px 20px; align-items: center; border: 1px solid var(--line); border-radius: 14px; background: var(--surface); padding: 16px 18px; color: var(--text); transition: border-color .15s, box-shadow .15s; }
.uni-pos:hover { border-color: var(--line-2); text-decoration: none; box-shadow: var(--shadow); }
.uni-posmain { display: flex; align-items: center; gap: 12px; min-width: 0; }
.uni-postitle { display: flex; align-items: center; gap: 8px; flex-wrap: wrap; }
.uni-postitle b { font-size: 16px; }
.uni-posid { font-size: 12.5px; color: var(--text-3); font-variant-numeric: tabular-nums; }
.uni-posmeta { display: flex; align-items: center; gap: 6px 12px; flex-wrap: wrap; font-size: 13px; margin-top: 4px; }
.uni-poscol { font-size: 13.5px; display: grid; gap: 3px; font-variant-numeric: tabular-nums; }
.uni-poscol .k { font-size: 12px; color: var(--text-3); }
.uni-st { display: inline-flex; align-items: center; gap: 6px; font: 600 12.5px var(--sans); }
.uni-st::before { content: ""; width: 8px; height: 8px; border-radius: 50%; background: currentColor; }
.uni-st.in { color: var(--exact); }
.uni-st.out { color: var(--divergent); }
.uni-st.closed { color: var(--text-3); }
.uni-range { position: relative; height: 8px; border-radius: 4px; background: var(--bg-2); border: 1px solid var(--line); margin: 14px 0 22px; }
.uni-range .band { position: absolute; top: -1px; bottom: -1px; background: var(--mapped-bg); border: 1px solid var(--mapped); border-radius: 4px; }
.uni-range .cur { position: absolute; top: -5px; width: 2px; height: 16px; background: var(--text); }
.uni-range .cur::after { content: attr(data-label); position: absolute; top: 16px; left: 50%; transform: translateX(-50%); font-size: 11px; color: var(--text-2); white-space: nowrap; }
.uni-two { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 10px; }
.uni-pricebox { background: var(--bg-2); border-radius: 12px; padding: 10px 12px; display: grid; gap: 2px; text-align: center; }
.uni-pricebox .k { font-size: 12.5px; color: var(--text-3); }
.uni-pricebox input { border: 0; background: transparent; color: var(--text); font: 600 20px var(--sans); text-align: center; width: 100%; outline: none; font-variant-numeric: tabular-nums; }
.uni-pricebox .u { font-size: 12px; color: var(--text-3); }
.uni-stepbtns { display: flex; justify-content: center; gap: 6px; }
.uni-stepbtns button { border: 1px solid var(--line-2); background: var(--surface); color: var(--text); border-radius: 7px; width: 28px; height: 24px; cursor: pointer; font: 600 13px var(--sans); }
.uni-tiers { display: grid; grid-template-columns: repeat(4, minmax(0, 1fr)); gap: 8px; }
.uni-tier { border: 1px solid var(--line-2); border-radius: 10px; background: var(--surface); color: var(--text); padding: 8px 10px; text-align: left; cursor: pointer; font: inherit; display: grid; gap: 2px; }
.uni-tier b { font-size: 14px; }
.uni-tier span { font-size: 12px; color: var(--text-3); }
.uni-tier[aria-pressed="true"] { border-color: var(--text); box-shadow: inset 0 0 0 1px var(--text); }
.uni-steps { display: grid; gap: 16px; grid-template-columns: minmax(0, 1fr); }
.uni-step { min-width: 0; }
.uni-step h3 { font-size: 14.5px; margin: 0 0 8px; }
.uni-pairpick { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 10px; }
.uni-pairpick .uni-tok { width: 100%; justify-content: flex-start; height: 44px; border-radius: 12px; padding: 0 12px 0 6px; }
.uni-pairpick .uni-tok .chev { margin-left: auto; }
.uni-view [hidden] { display: none !important; }
.uni-step .uni-pct { margin: 8px 0 10px; }
.uni-pct { display: flex; gap: 6px; flex-wrap: wrap; }
.uni-pct button { border: 1px solid var(--line-2); background: var(--surface); color: var(--text); border-radius: 999px; padding: 4px 12px; cursor: pointer; font: 550 13px var(--sans); }
.uni-pct button[aria-pressed="true"] { background: var(--text); color: var(--bg); border-color: var(--text); }
.uni-slider { width: 100%; }
.uni-bigpct { font: 650 34px var(--sans); letter-spacing: -.02em; }
.uni-contracts { margin-top: 36px; }
.uni-activity:has(.txlist:empty) { display: none; }
.uni-tamt { display: inline-flex; align-items: center; gap: 6px; white-space: nowrap; font-variant-numeric: tabular-nums; }
.uni-txamts { display: inline-flex; align-items: center; flex-wrap: wrap; gap: 2px 4px; }
.uni-max { border: 0; background: var(--neutral-bg); color: var(--text); font: 600 12px var(--sans); border-radius: 6px; padding: 2px 7px; margin-left: 4px; cursor: pointer; }
.uni-max:hover { background: var(--line-2); }
details.uni-raw { margin-top: 12px; font-size: 13px; }
details.uni-raw > summary { cursor: pointer; color: var(--text-2); list-style: none; display: inline-flex; align-items: center; gap: 6px; }
details.uni-raw > summary::-webkit-details-marker { display: none; }
details.uni-raw > summary::before { content: ""; width: 6px; height: 6px; border-right: 1.5px solid currentColor; border-bottom: 1.5px solid currentColor; transform: rotate(-45deg); transition: transform .15s; }
details.uni-raw[open] > summary::before { transform: rotate(45deg); }
details.uni-raw > dl, details.uni-raw > p, details.uni-raw > ol, details.uni-raw > div { margin-top: 8px; }
details.uni-raw dd.mono { font-size: 12.5px; }
.uni-skline { display: block; height: 14px; border-radius: 6px; background: linear-gradient(90deg, var(--bg-2), var(--line), var(--bg-2)); background-size: 200% 100%; animation: uni-shim 1.2s linear infinite; }
.uni-skline { display: inline-block; width: 64px; vertical-align: middle; }
@keyframes uni-shim { from { background-position: 200% 0; } to { background-position: -200% 0; } }
.uni-stats .wide { grid-column: 1 / -1; }
.uni-bal { display: grid; gap: 8px; margin-top: 4px; }
.uni-balrow { display: flex; justify-content: space-between; gap: 10px; flex-wrap: wrap; font-size: 14.5px; font-weight: 550; }
.uni-balbar { height: 6px; border-radius: 3px; background: var(--exact); opacity: .85; overflow: hidden; }
.uni-balbar i { display: block; height: 100%; background: var(--brand); }
.uni-price { margin-top: 6px; font-size: 15px; }
.uni-chart .area { stroke: none; }
.uni-chart .dot.now { fill: var(--brand); stroke: var(--surface); stroke-width: 2; }
.uni-review .uni-rvside { background: var(--bg-2); border-radius: 12px; padding: 12px 14px; }
.uni-rvarrow { display: flex; justify-content: center; color: var(--text-3); margin: -6px 0; }
.uni-review .big .num { font-variant-numeric: tabular-nums; }
.uni-rvdl { border-top: 1px solid var(--line); padding-top: 10px; }
.uni-bigval { font: 650 26px var(--sans); letter-spacing: -.02em; margin-bottom: 8px; }
dl.uni-tokdl dt { display: inline-flex; align-items: center; gap: 8px; color: var(--text); }
.uni-pools th.num, .uni-txs th.num { text-align: right; }
.uni-foot { margin-top: 10px; max-width: 820px; }
.uni-stats-top { grid-template-columns: repeat(3, minmax(0, 1fr)); }
@media (max-width: 860px) {
  .uni-grid { grid-template-columns: minmax(0, 1fr); }
}
@media (max-width: 560px) {
  .uni-tiers { grid-template-columns: repeat(2, minmax(0, 1fr)); }
  .uni-amt { font-size: 26px; }
  .uni-pos { grid-template-columns: minmax(0, 1fr) minmax(0, 1fr); }
  .uni-posmain { grid-column: 1 / -1; }
  .uni-pairpick { grid-template-columns: minmax(0, 1fr); }
  .uni-nav .btn { width: 100%; justify-content: center; }
}
/* phones: dialogs are bottom sheets, rows and controls are thumb-sized */
@media (max-width: 720px) {
  dialog.uni-dlg { margin: auto 0 0; width: 100%; max-width: 100%; max-height: 88vh; max-height: 88dvh; border-radius: 18px 18px 0 0; border-bottom: 0;
    padding-bottom: env(safe-area-inset-bottom); animation: uni-sheet .22s ease-out; }
  .uni-dlghead { padding: 16px 16px 10px; }
  .uni-dlghead::before { content: ""; position: absolute; left: 50%; top: 6px; width: 36px; height: 4px; margin-left: -18px; border-radius: 2px; background: var(--line-2); }
  .uni-x { padding: 10px; margin: -6px -6px -6px 0; }
  .uni-list { max-height: none; }
  .uni-item { min-height: 56px; }
  .uni-search, .uni-inline input, .uni-pricebox input { font-size: 16px; }
  .uni-search { height: 44px; }
  .uni-chip { min-height: 36px; padding-right: 12px; }
  .uni-tok { height: 40px; }
  .uni-flip { width: 44px; height: 44px; top: -22px; }
  .uni-gear { min-height: 44px; min-width: 44px; justify-content: center; }
  .uni-seg button { min-height: 40px; }
  .uni-subtabs a { padding: 10px 14px; }
  .uni-pct button { min-height: 40px; padding: 6px 14px; }
  .uni-max { position: relative; padding: 4px 9px; }
  .uni-max::before { content: ""; position: absolute; inset: -12px -6px; }
  .uni-tag { font-size: 12px; }
  .uni-table td, .uni-table th { white-space: normal; }
}
@keyframes uni-sheet { from { transform: translateY(40px); opacity: .4; } }
`;
