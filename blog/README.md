# The aoc-nimony devlog

Dated posts about the app, learning Nimony and its standard library, and Advent of Code.
They are [nimib](https://github.com/pietroppeter/nimib) pages, built into `dist/blog/` and served
with the app at https://pietroppeter.github.io/aoc-nimony/blog/.

- `posts/slug.nim`: one post (`slug` a Nim identifier, like `nimony_tables`). It starts with
  `## title:`, `## date: YYYY-MM-DD`, `## summary:` and `## tags:` lines (the index reads them),
  then `nbInit` and `nbPost`. It is published as `dist/blog/YYYY-MM-DD-slug.html` (`_` as `-`).
- `snippets/slug/`: the post's code samples. `name.nim` is Nimony, shown with
  `nbNimony("name")` together with `name.out`, its output from the app itself;
  `nim2/name.nim` is Nim 2, shown with `nbNim2("name")` and run when the page is built.
- `index.nim`: the list of posts. `lib/`: `post.nim` (page setup), `blocks.nim` (contents with
  links back, notes, timelines, samples), `style.nim` (every colour and rule).

## Build

From the repo root, with Nim 2.2 (nimib does not run on Nimony yet) and `libpcre3`:

```sh
git clone https://github.com/pietroppeter/claude-artifacts ../claude-artifacts   # review mode
sh blog/deps.sh                              # nimib, tabelline and deps, pinned, into blog/deps/
NODE_PATH=$(npm root -g) node tools/snippets.mjs blog/snippets/*/*.nim   # Nimony samples, run by the app (Playwright);
                                             # a sample meant to fail starts with `# expect: compile error`
nim r blog/build.nim                         # posts and index into dist/blog/
```

Commit the `.out` files and `dist/blog/`: Pages deploys `dist/` as it is. Check a page on a phone
width with `node phonecheck.js dist/blog/*.html` (from claude-artifacts `tools/`).
