## The devlog's custom blocks. Classes only: every style is in style.nim.
import std/[strformat, strutils, os, osproc]
import nimib
import nimib/highlight

func esc*(s: string): string = s.multiReplace(("&", "&amp;"), ("<", "&lt;"), (">", "&gt;"), ("\"", "&quot;"))
proc inlineMd*(md: string): string = markdownToHtml(md).strip.replace("<p>", "").replace("</p>", "")

newNbBlock(NbLede):
  text: string
  toHtml:
    &"""<div class="lede">{markdownToHtml(blk.text)}</div>"""

template nbLede*(ttext: string) =
  ## The paragraph under the title.
  nb.add newNbLede(text = ttext)

newNbBlock(NbTldr):
  text: string
  toHtml:
    &"""<div class="tldr"><span class="tldr-label">The short version</span>{markdownToHtml(blk.text)}</div>"""

template nbTldr*(ttext: string) =
  ## The short version, in a box: a Markdown list.
  nb.add newNbTldr(text = ttext)

type NoteKind* = enum
  nkAside = "aside"       ## a remark
  nkCareful = "careful"   ## a caveat, a trap, or something not verified
  nkNim2 = "nim2"         ## what it means for Nim 2 users

func noteLabel(k: NoteKind): string =
  case k
  of nkAside: "Aside"
  of nkCareful: "Careful"
  of nkNim2: "For Nim 2 users"

newNbBlock(NbNote):
  level: NoteKind
  text: string
  toHtml:
    &"""<aside class="note {blk.level}"><span class="note-label">{noteLabel(blk.level)}</span>{markdownToHtml(blk.text)}</aside>"""

template nbNote*(tkind: NoteKind, ttext: string) =
  ## A labelled aside: `nbNote(nkCareful, "...")`.
  nb.add newNbNote(level = tkind, text = ttext)

newNbBlock(NbToc):
  items: seq[(string, string)]   ## (anchor, Markdown label)
  toHtml:
    var s = """<nav class="toc" id="toc"><span class="toc-label">Contents</span><ol>"""
    for (a, label) in blk.items:
      s.add &"""<li><a href="#{a}">{inlineMd(label)}</a></li>"""
    s & "</ol></nav>"

template nbToc*(titems: seq[(string, string)]) =
  ## The table of contents. Every chapter links back to it.
  nb.add newNbToc(items = titems)

newNbBlock(NbChapter):
  id: string
  title: string    ## Markdown
  toHtml:
    &"""<h2 id="{blk.id}">{inlineMd(blk.title)}<a class="ch-top" href="#toc">↑ Contents</a></h2>"""

template nbChapter*(tid, ttitle: string) =
  ## A chapter heading with an anchor and a link back to the contents.
  nb.add newNbChapter(id = tid, title = ttitle)

type Event* = tuple[date, url: string; big: bool; text: string]   ## text in Markdown; url: the source

newNbBlock(NbEvents):
  events: seq[Event]
  toHtml:
    var s = """<ol class="events">"""
    for e in blk.events:
      let date = if e.url.len > 0: &"""<a href="{e.url}">{esc(e.date)}</a>""" else: esc(e.date)
      let cls = if e.big: " class=\"big\"" else: ""
      s.add &"""<li{cls}><span class="ev-date">{date}</span><div class="ev-text">{markdownToHtml(e.text)}</div></li>"""
    s & "</ol>"

template nbEvents*(tevents: seq[Event]) =
  ## A timeline: date (linked to its source) and what happened; `big` events get a gold dot.
  nb.add newNbEvents(events = tevents)

newNbBlock(NbSource):
  code: string
  toHtml:
    let code = highlightNim(blk.code.strip(chars = {'\n'}))
    &"""<pre><code class="nim hljs">{code}</code></pre>"""

template nbSource*(tcode: string) =
  ## Quoted Nim source (not run), highlighted at build time: Markdown fences are not.
  nb.add newNbSource(code = tcode)

# ------------------------------------------------------------------ code samples that were run

newNbBlock(NbRun):
  lang: string      ## "nimony" or "nim2"
  label: string     ## Markdown: what ran it
  file: string      ## the sample's path, shown in the caption
  code: string
  output: string
  failed: bool
  toHtml:
    let cls = if blk.lang == "nim2": "run nim2" else: "run"
    let outCls = if blk.failed: "out fail" else: "out"
    var s = &"""<figure class="{cls}"><figcaption><b>{inlineMd(blk.label)}</b><span>{esc(blk.file)}</span></figcaption>"""
    s.add &"""<pre><code class="nim hljs">{highlightNim(blk.code.strip(leading = false))}</code></pre>"""
    if blk.output.len > 0:
      s.add &"""<pre class="{outCls}">{esc(blk.output.strip(leading = false))}</pre>"""
    s & "</figure>"

proc snippetDir*(nb: Nb): string =
  ## `blog/snippets/<post>`: the code samples of the post being built.
  nb.doc.thisFile.string.parentDir.parentDir / "snippets" / nb.doc.thisFile.string.splitFile.name

proc nimonyRun*(dir, name: string): NbRun =
  let src = dir / name & ".nim"
  let outFile = dir / name & ".out"
  if not fileExists(outFile):
    quit "no output for " & src & ": run node tools/snippets.mjs on it"
  let output = readFile(outFile)
  newNbRun(lang = "nimony", label = "Nimony, compiled and run by the app",
    file = src.relativePath(dir.parentDir), code = readFile(src), output = output,
    failed = output.startsWith("compile error") or output.contains("exit code "))

proc nim2Run*(dir, name: string): NbRun =
  let src = dir / "nim2" / name & ".nim"
  let (output, code) = execCmdEx("nim r --hints:off --warnings:off " & quoteShell(src))
  newNbRun(lang = "nim2", label = "Nim " & NimVersion & ", run when this page was built",
    file = src.relativePath(dir.parentDir), code = readFile(src), output = output, failed = code != 0)

template nbNimony*(name: string) =
  ## A Nimony sample, `snippets/<post>/<name>.nim`, with the output the AoC app itself gave
  ## (`<name>.out`, written by `node tools/snippets.mjs`: the app's wasm Nimony, in Chromium).
  nb.add nimonyRun(nb.snippetDir, name)

template nbNim2*(name: string) =
  ## A Nim 2 sample, `snippets/<post>/nim2/<name>.nim`, run with Nim 2 when the page is built.
  nb.add nim2Run(nb.snippetDir, name)

# ------------------------------------------------------------------ posts and the index

type PostMeta* = object
  file*, date*, title*, summary*: string
  tags*: seq[string]

proc postMeta*(path: string): PostMeta =
  ## A post is `blog/posts/<slug>.nim` (a Nim identifier, like `nimony_tables`) and starts with
  ## `## title:`, `## date:` (YYYY-MM-DD), `## summary:` and `## tags:` lines. It is published
  ## as `<date>-<slug>.html`, with `_` as `-`.
  for line in lines(path):
    if not line.startsWith("## "): break
    let l = line[3 .. ^1]
    if l.startsWith("title:"): result.title = l[6 .. ^1].strip
    elif l.startsWith("date:"): result.date = l[5 .. ^1].strip
    elif l.startsWith("summary:"): result.summary = l[8 .. ^1].strip
    elif l.startsWith("tags:"):
      for t in l[5 .. ^1].split(','): result.tags.add t.strip
  if result.date.len != 10 or result.title.len == 0:
    quit path & ": a post starts with `## title:` and `## date: YYYY-MM-DD` lines"
  result.file = result.date & "-" & path.splitFile.name.replace('_', '-') & ".html"

func niceDate*(iso: string): string =
  ## 2026-12-02 -> 2 Dec 2026
  const months = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
  &"{parseInt(iso[8..9])} {months[parseInt(iso[5..6]) - 1]} {iso[0..3]}"

newNbBlock(NbPostHead):
  meta: PostMeta
  toHtml:
    var tags = ""
    for t in blk.meta.tags: tags.add &"<span>{esc(t)}</span>"
    &"""<p class="crumbs"><a href="index.html">← aoc-nimony devlog</a></p><p class="dateline"><time datetime="{blk.meta.date}">{niceDate(blk.meta.date)}</time></p><h1>{esc(blk.meta.title)}</h1><p class="tags">{tags}</p>"""

newNbBlock(NbPosts):
  posts: seq[PostMeta]
  toHtml:
    var s = """<ol class="posts">"""
    for p in blk.posts:
      s.add &"""<li><time datetime="{p.date}">{niceDate(p.date)}</time><a href="{p.file}">{esc(p.title)}</a><p>{inlineMd(p.summary)}</p></li>"""
    s & "</ol>"

template nbPosts*(tposts: seq[PostMeta]) =
  nb.add newNbPosts(posts = tposts)

# ------------------------------------------------------------------ nph, the formatter

newNbBlock(NbFormat):
  file: string      ## the sample's path, shown in the caption
  code: string
  formatted: string ## nph's output, or its error
  failed: bool
  toHtml:
    var s = &"""<figure class="run"><figcaption><b>Before</b><span>{esc(blk.file)}</span></figcaption>"""
    s.add &"""<pre><code class="nim hljs">{highlightNim(blk.code.strip(leading = false))}</code></pre></figure>"""
    if blk.failed:
      s.add &"""<figure class="run"><figcaption><b>nph says</b><span>the app's Format button, run when this page was built</span></figcaption><pre class="out fail">{esc(blk.formatted.strip(leading = false))}</pre></figure>"""
    else:
      s.add &"""<figure class="run"><figcaption><b>After Format</b><span>the app's nph, run when this page was built</span></figcaption>"""
      s.add &"""<pre><code class="nim hljs">{highlightNim(blk.formatted.strip(leading = false))}</code></pre></figure>"""
    s

proc nphRun*(dir, name: string): NbFormat =
  ## formats `<dir>/<name>.nim` with app/assets/nph.js.gz (tools/nph/fmt.mjs, needs node)
  let src = dir / name & ".nim"
  let root = dir.parentDir.parentDir.parentDir
  let (output, code) = execCmdEx("node " & quoteShell(root / "tools/nph/fmt.mjs") & " < " & quoteShell(src))
  newNbFormat(file = src.relativePath(dir.parentDir), code = readFile(src), formatted = output, failed = code != 0)

template nbFormat*(name: string) =
  ## A sample, `snippets/<post>/<name>.nim`, before and after the app's Format button (nph).
  nb.add nphRun(nb.snippetDir, name)
