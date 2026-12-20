# bk/scratch

Lean files written without a compiler at hand. They are not part of the library and no
gate reads them. `python3 scripts/bk_relay.py scratch` (a step of the CI `lean` job, and of
`make bk-check`) compiles each `*.lean` here by itself and prints one verdict per file.
A file cannot import another scratch file; it can import anything in `formal/`.

When a file compiles without `sorry` it moves into `formal/Konigsberg/Areas/Coloring/Mozhan/`
and gets its claims into that folder's `status.toml`.

Empty at the moment: `Exchange.lean` and `Mozhan.lean` were promoted on 19 December 2026.
