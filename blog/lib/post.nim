## What every devlog page starts with: the site's style, its output path in dist/blog/,
## the review mode and, for a post, the date line and title from the post's own header.
import std/os
import nimib
import review          # tabelline's review mode, from claude-artifacts shared/review
import ./[style, blocks]
export style, blocks, review

proc outDir*(nb: Nb): string =
  ## `dist/blog/` of the repository: Pages serves it at /aoc-nimony/blog/.
  currentSourcePath().parentDir.parentDir.parentDir / "dist" / "blog"

template nbPost*(pageVersion = 1) =
  ## Call right after `nbInit` in `blog/posts/<slug>.nim`.
  let meta {.inject.} = postMeta(nb.doc.thisFile.string)
  nb.doc.filename = nb.outDir / meta.file
  nb.title = meta.title
  nb.useBlogStyle
  nbReview(tversion = pageVersion, tpage = "aoc-nimony/" & meta.file,
    tsource = "blog/posts/" & nb.doc.thisFile.string.extractFilename)
  nb.add newNbPostHead(meta = meta)
