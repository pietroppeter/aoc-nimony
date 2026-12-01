# aoc-nimony

Solve Advent of Code on your phone, in [Nimony](https://github.com/nim-lang/nimony), with no server and no C compiler.
Nimony's own compiler tools, compiled to WebAssembly by Nimony, run in a browser worker and compile your solution to wasm.
The app itself (`app/app.nim`) is Nimony too, compiled with `nimony j --browser`.

Live: [Nimony AoC artifact](https://claude.ai/artifact/WZZ5NErntvPv2613VjghKe). Its About tab is the full write-up: pipeline, patches, numbers, limits and bugs found.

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
| `std/aoc.nim` | `import std/aoc`: `lines()`, `blocks()`, `grid()`, `ints()`, `ints64()`, `answer()`, `run()` |
| `patches/` | `nimony.diff` (against nim-lang/nimony 51aa83ad) and `nativenif.diff` (against nim-lang/nativenif 35c56a55) |
| `tools/` | `wb.sh` (tool to wasm), `assets.sh` (std cache and packs), `build.py` (page), `pack.py`, `stdindex.py`, `prelude.nim` |
| `examples/` | solutions used as tests |

## Build

Only `build.py` is needed to change the UI; the assets are committed.

```sh
git clone https://github.com/pietroppeter/claude-artifacts ../claude-artifacts   # review mode
NIMONY=/nimony python3 tools/build.py   # app.nim -> app.js, writes dist/
```

`dist/` is what gets published. The artifact host serves no `.gz`, so `build.py` writes the assets as `*.gz.b64.txt` and the worker decodes them.

To rebuild the toolchain: apply `patches/` to nimony and nativenif (as siblings), build `bin/nimony` and `bin/jorogumo`, copy the nimony checkout to `/nimony`, then `tools/wb.sh nifler2` (and nimsem, shoggoth, jorogumo), copy the `.wasm.gz` files to `app/assets/`, and run `tools/assets.sh`. If the std cache hash changes, update `STD`, `xdir` and `optionkey` in `app/worker.js`.
