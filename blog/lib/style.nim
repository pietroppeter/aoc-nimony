## The style module of the devlog: every colour and CSS rule, from named tokens.
## A winter notebook: cream paper, night-blue ink, pine green for Nimony, star gold for
## highlights, berry red for warnings. Fonts: Literata (text) and JetBrains Mono (code).
import std/json
import nimib

const
  fonts = """<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Literata:ital,opsz,wght@0,7..72,400;0,7..72,600;0,7..72,700;1,7..72,400&family=JetBrains+Mono:wght@400;600&display=swap" rel="stylesheet">"""
  tokens = {
    "--paper": "#fbf8f1", "--ink": "#1b2436", "--muted": "#5c6372", "--line": "#ddd6c6",
    "--card": "#ffffff", "--pine": "#1f6f50", "--pine-soft": "#e2f0e8", "--gold": "#c99700",
    "--gold-soft": "#f8efcf", "--berry": "#b0303a", "--berry-soft": "#f7e2e3", "--nim2": "#3b5ba5",
    "--nim2-soft": "#e4eaf7", "--code-bg": "#ffffff", "--out-bg": "#1b2436", "--out-ink": "#eef0e6",
    "--kw": "#8a1f5c", "--str": "#2d6e3a", "--num": "#9a5300", "--com": "#8a857b", "--type": "#1f5f8a",
    # the names the review mode (shared/review, tabelline's) reads, from this site's own
    "--surface": "#ffffff", "--shade": "#efe9dc", "--secondary": "#5fae8c", "--secondary-soft": "#d6ece0",
    "--primary-text": "#8a3550", "--neutral-1": "#efe9dc",
    "--font": "Literata, Georgia, serif", "--mono": "\"JetBrains Mono\", ui-monospace, monospace"}

  css = """
html{-webkit-text-size-adjust:100%}
body{margin:0 auto;max-width:44rem;padding:1rem max(1rem,env(safe-area-inset-right)) 3rem max(1rem,env(safe-area-inset-left));
  background:var(--paper);color:var(--ink);font:400 17px/1.62 var(--font)}
h1{font-size:1.9rem;line-height:1.18;margin:.6rem 0 .4rem}
h2{font-size:1.3rem;line-height:1.3;margin:2.4rem 0 .6rem;padding-top:.6rem;border-top:2px solid var(--ink);scroll-margin-top:.5rem}
h3{font-size:1.06rem;margin:1.6rem 0 .4rem}
a{color:var(--ink);text-decoration-color:var(--pine);text-underline-offset:2px}
code{font:13px/1.45 var(--mono);background:var(--pine-soft);padding:0 .25em;border-radius:3px;overflow-wrap:anywhere}
header,footer{font-size:.85rem;color:var(--muted)}
header a,footer a{color:var(--muted)}
header code{background:none;font:inherit;padding:0}
hr{border:0;border-top:1px solid var(--line)}
table{border-collapse:collapse;width:100%;font-size:.88rem;margin:.8rem 0;display:block;overflow-x:auto}
th,td{border-bottom:1px solid var(--line);padding:.35rem .5rem .35rem 0;text-align:left;vertical-align:top}
th{border-bottom:2px solid var(--ink)}
td code,th code{font-size:12px}
/* code: small, scrolling inside its box, highlighted at build time (nimib-theme) */
body pre{overflow-x:auto;background:var(--code-bg);border:1px solid var(--line);border-radius:4px;padding:.6rem .7rem;margin:0}
body pre > code{display:block;overflow-x:auto;font:13px/1.45 var(--mono);background:transparent;padding:0;white-space:pre}
body pre.nb-output,body pre.out{font:12.5px/1.45 var(--mono);background:var(--out-bg);color:var(--out-ink);border-color:var(--out-bg);white-space:pre;overflow-x:auto}
.hljs-keyword,.hljs-selector-tag{color:var(--kw);font-weight:600}
.hljs-string,.hljs-template-string{color:var(--str)}
.hljs-number,.hljs-literal{color:var(--num)}
.hljs-comment,.hljs-meta{color:var(--com);font-style:italic}
.hljs-type,.hljs-built_in,.hljs-title{color:var(--type)}
/* blocks (blocks.nim) */
.crumbs{font-size:.85rem;margin:.4rem 0 0}
.crumbs a{color:var(--pine);font-weight:600;text-decoration:none}
.dateline{font:600 12.5px/1.4 var(--mono);color:var(--muted);margin:0 0 .3rem;letter-spacing:.02em}
.tags span{display:inline-block;font:600 11.5px/1.6 var(--mono);color:var(--pine);background:var(--pine-soft);border-radius:3px;padding:0 .4em;margin:0 .3em .2em 0}
.lede{font-size:1.1rem;color:var(--muted);margin:.2rem 0 1rem}
.tldr{background:var(--card);border:1px solid var(--line);border-left:6px solid var(--gold);padding:.4rem 1rem;margin:1rem 0}
.tldr-label,.toc-label{display:block;font-weight:700;font-size:.78rem;letter-spacing:.06em;text-transform:uppercase;color:var(--muted);margin-top:.4rem}
.tldr ul{padding-left:1.1rem;margin:.4rem 0}
.tldr li{margin:.25rem 0}
.toc{margin:1rem 0;padding:.3rem 1rem;border:1px solid var(--line);background:var(--card)}
.toc ol{margin:.4rem 0;padding-left:1.3rem}
.toc li{margin:.2rem 0}
h2 .ch-top{display:block;font:600 .78rem/1.4 var(--font);color:var(--pine);text-decoration:none;margin-top:.2rem}
aside.note{background:var(--card);border:1px solid var(--line);border-left:5px solid var(--muted);padding:.5rem .9rem;margin:1rem 0;font-size:.95rem}
aside.note.aside{border-left-color:var(--pine);background:var(--pine-soft)}
aside.note.careful{border-left-color:var(--berry);background:var(--berry-soft)}
aside.note.nim2{border-left-color:var(--nim2);background:var(--nim2-soft)}
aside.note .note-label{display:block;font-weight:700;font-size:.8rem;letter-spacing:.06em;text-transform:uppercase;color:var(--muted)}
aside.note p{margin:.3rem 0}
figure.run{margin:1rem 0;border:1px solid var(--line);border-top:4px solid var(--pine);border-radius:4px;background:var(--card)}
figure.run.nim2{border-top-color:var(--nim2)}
figure.run.other{border-top-color:var(--gold)}
figure.run.other figcaption b{color:var(--ink)}
figure.run figcaption a.try{margin-left:auto;font-weight:600;color:var(--pine);text-decoration:none}
figure.run figcaption{display:flex;flex-wrap:wrap;gap:.1rem .6rem;align-items:baseline;font-size:.8rem;color:var(--muted);padding:.35rem .7rem}
figure.run figcaption b{color:var(--pine);font-weight:700}
figure.run.nim2 figcaption b{color:var(--nim2)}
figure.run pre{border-width:1px 0 0;border-radius:0}
figure.run pre.out{border-radius:0 0 3px 3px}
figure.run pre.out.fail{background:var(--berry);border-color:var(--berry)}
ol.events{list-style:none;padding:0;margin:1rem 0;border-left:2px solid var(--line)}
ol.events li{position:relative;padding:0 0 .7rem 1rem}
ol.events li::before{content:"";position:absolute;left:-6px;top:.45rem;width:10px;height:10px;border-radius:50%;background:var(--pine)}
ol.events li.big::before{background:var(--gold);width:12px;height:12px;left:-7px}
ol.events .ev-date{display:block;font:600 12.5px/1.4 var(--mono);color:var(--muted)}
ol.events .ev-date a{color:var(--muted)}
ol.events .ev-text p{margin:.1rem 0 .3rem}
ol.posts{list-style:none;padding:0;margin:1.2rem 0}
ol.posts li{background:var(--card);border:1px solid var(--line);border-left:5px solid var(--pine);padding:.5rem .9rem;margin:0 0 .8rem}
ol.posts time{display:block;font:600 12.5px/1.4 var(--mono);color:var(--muted)}
ol.posts a{font-weight:700;font-size:1.08rem;text-decoration:none}
ol.posts p{margin:.2rem 0 .3rem;font-size:.95rem;color:var(--muted)}
"""

proc useBlogStyle*(nb: var Nb) =
  ## Replace nimib's default theme (water.css and highlight.js from CDNs) with the site's own
  ## CSS, so every page is self-contained. Code is highlighted at build time by nimib.
  var root = ":root{"
  for (name, value) in tokens:
    root.add name & ":" & value & ";"
  root.add "}"
  nb.doc.context["stylesheet"] = %(fonts & "<style>" & root & css & "</style>")
  nb.doc.context["highlight"] = %""
  nb.doc.context["highlightJs"] = %""
  nb.doc.context["disableHighlightJs"] = %true
