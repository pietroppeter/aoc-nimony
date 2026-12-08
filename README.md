# aoc-nimony

Solve Advent of Code on your phone, in [Nimony](https://github.com/nim-lang/nimony), with no server and no C compiler.
Nimony's own compiler tools, compiled to WebAssembly by Nimony, run in a browser worker and compile your solution to wasm.
The app itself (`app/app.nim`) is Nimony too, compiled with `nimony j --browser`.

License: MIT. Live: https://pietroppeter.github.io/aoc-nimony/ (also as a [claude.ai artifact](https://claude.ai/artifact/WZZ5NErntvPv2613VjghKe)). Its About tab is the full write-up: pipeline, patches, numbers, limits and bugs found.

## Layout

| Path | What |
|---|---|
| `app/app.nim` | the UI: editor highlighter, inputs and answer checks, output, std browser and search, guides |
| `app/index.src.html` | page shell, theme and JS glue (editor keys, storage, workers) |
| `app/report.html` | the About tab |
| `app/kernel.js` | Linux syscall "kernel" over an in-memory FS, the host of every wasm tool |
| `app/driver.js` | the `nimony w` build plan replayed in the browser: nifler2, nimsem, shoggoth c/dl/de, jorogumo w |
| `app/worker.js`, `app/pack.js` | compile and run workers, asset unpacking |
| `app/assets/` | built assets: the four tools as `*.wasm.gz`, precompiled std (`cache.pack.gz`), std sources and docs (`src.pack.gz`), `stdindex.json` |
| `std/aoc.nim` | `import std/aoc`: `lines()`, `blocks()`, `grid()`, `ints()`, `ints64()`, `isTest()`, `answer()`, `run()` |
| `std/pecan.nim` | `import std/pecan`: parser combinators after [Possum](https://github.com/mulias/possum_parser_language) (`arraySep`, `find`, `*>`, `parser(T):` blocks, `show`); see the [devlog post](https://pietroppeter.github.io/aoc-nimony/blog/2026-12-04-pecan.html) |
| `patches/` | `nimony.diff` (against nim-lang/nimony 51aa83ad) and `nativenif.diff` (against nim-lang/nativenif 35c56a55) |
| `tools/` | all Nimony or shell: `build.nim` (page), `wb.sh` (tool to wasm), `assets.sh` (std cache and packs, with `pack.nim` and `stdindex.nim`), `prelude.nim` (the std modules to precompile) |
| `tools/nph/` | the Format button's formatter: [nph](https://github.com/arnetheduck/nph) compiled to JS with Nim 2.2.4 (`nim r tools/nph/build.nim` writes `app/assets/nph.js.gz`); `nimony.patch` (Nimony syntax) and `js.patch` (JS backend); see the devlog post |
| `dist/ui/<name>/` | the editor's UI branches (`lines`: a select mode for lines and blocks; `strip`: a token bar computed by `suggest` in `app.nim`; `both`), the same page with `data-ui` and `data-root="../../"`; the Editor picker under the code switches them in place too |
| `dist/` | the built page, committed; `.github/workflows/pages.yml` deploys it to GitHub Pages on every push to main |
| `examples/` | solutions used as tests |
| `blog/` | the devlog: dated nimib posts built into `dist/blog/` ([blog/README.md](blog/README.md)), live at https://pietroppeter.github.io/aoc-nimony/blog/ |
| `tools/puzzleurl.nim` | `puzzleurl FILE`: a link that opens the app with a day's puzzle text and examples (`#p=`, the paste format deflated and base64url-encoded); see the file's header for the format |
| `tools/snippets.mjs` | runs the devlog's Nimony samples with the app itself (headless Chromium) and saves their output (`.out`) and a share link to open each in the app (`.url`); `x.input` becomes the sample's `input.txt` |

## Build

Only `build.nim` is needed to change the UI; the assets are committed.

```sh
git clone https://github.com/pietroppeter/claude-artifacts ../claude-artifacts   # review mode
NIMONY=/nimony /nimony/bin/nimony c -r tools/build.nim   # from the repo root: app.nim -> app.js, writes dist/
```

Commit `dist/`: Pages deploys it as is, and it is also what gets published as the artifact. The artifact host serves no `.gz`, so `build.nim` writes the assets as `*.gz.b64.txt` and the worker decodes them.

To rebuild the toolchain: apply `patches/` to nimony and nativenif (as siblings), build `bin/nimony` and `bin/jorogumo`, copy the nimony checkout to `/nimony`, then `tools/wb.sh nifler2` (and nimsem, shoggoth, jorogumo), copy the `.wasm.gz` files to `app/assets/`, and run `tools/assets.sh`. If the std cache hash changes, update `STD`, `xdir` and `optionkey` in `app/worker.js`.
