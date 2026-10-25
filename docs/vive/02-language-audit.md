# The 100-language audit

All 100 entries have a substantive dossier and an explicit evidence review. Coverage does not mean every claim or deployment dimension is verified. No language-specific performance or agent benchmark was run.

Source: [The 100 Top Programming Languages in 2025](https://www.bairesdev.com/blog/top-programming-languages/). Accessed 2026-10-24. Stated update: June 2nd 2026. The title still says 2025. Direct HTTP was blocked; rendered headings were extracted with the web tool. Exactly 100 contiguous headings were found, with no replacements. Canonical heading-array SHA-256: `8d69727ff8ba6d1cc93f8dff25b22d5b61f9ae4660dbe1437c90a81f4cbddbb8`.

The machine-readable snapshot preserves every heading. To reproduce, extract numbered H3 headings, compare number/name pairs, and report any drift instead of replacing entries. See `scripts/check_inventory.py`.

## Identity caveats

Assembly, SQL, Scheme, Lisp, Logo, APL, ML, Forth and Ladder Logic are families. Concrete dialects are named in dossiers. Visual Basic (14) is interpreted as VB.NET because the article discusses .NET; Classic Visual Basic (20) is separate. Lisp includes relatives separately listed here; they are retained as separate coverage entries, not counted as independent discoveries. ML (79) uses Standard ML; OCaml (85) is distinct. JScript differs from JavaScript. S differs from R. Curl differs from the curl HTTP utility. Q is interpreted as kdb+/q. Natural is a proper language name. LabVIEW is an environment containing the G dataflow language; OpenCL includes a kernel language and host API; SystemVerilog/VHDL are hardware languages. DiBOL descendant evidence does not establish original semantics.

## Coverage ledger

| Entry | Dossier | Review | Findings |
| --- | --- | --- | --- |
| 1 | [C](languages/001-c.md) | reviewed | PRO-001, CON-042, PRO-021, CON-002 |
| 2 | [Java](languages/002-java.md) | reviewed | PRO-032, CON-031, PRO-002 |
| 3 | [Python](languages/003-python.md) | reviewed | PRO-023, CON-013, CON-004 |
| 4 | [C++](languages/004-c.md) | reviewed | PRO-006, CON-007, PRO-002, PRO-040, CON-042, CON-037 |
| 5 | [C#](languages/005-c.md) | reviewed | PRO-006, CON-031, CON-005 |
| 6 | [JavaScript](languages/006-javascript.md) | reviewed | PRO-031, CON-006, CON-030 |
| 7 | [PHP](languages/007-php.md) | reviewed | PRO-015, CON-006 |
| 8 | [R](languages/008-r.md) | reviewed | PRO-004, CON-017 |
| 9 | [SQL](languages/009-sql.md) | reviewed | PRO-036, CON-034 |
| 10 | [Go](languages/010-go.md) | reviewed | PRO-024, CON-031, PRO-018, CON-010, CON-022 |
| 11 | [Swift](languages/011-swift.md) | reviewed | PRO-044, CON-020, CON-030, CON-009 |
| 12 | [Perl](languages/012-perl.md) | reviewed | PRO-042, CON-017 |
| 13 | [Assembly language](languages/013-assembly-language.md) | reviewed | PRO-021, CON-039 |
| 14 | [Visual Basic](languages/014-visual-basic.md) | reviewed | PRO-026, CON-006 |
| 15 | [Ruby](languages/015-ruby.md) | reviewed | PRO-011, CON-013 |
| 16 | [MATLAB](languages/016-matlab.md) | reviewed-with-gaps | PRO-004, CON-016 |
| 17 | [Objective-C](languages/017-objective-c.md) | reviewed | PRO-019, CON-009 |
| 18 | [Rust](languages/018-rust.md) | reviewed | PRO-029, CON-005, PRO-006, PRO-037, CON-004 |
| 19 | [Delphi/Object Pascal](languages/019-delphi-object-pascal.md) | reviewed-with-gaps | PRO-018, CON-016 |
| 20 | [Classic Visual Basic](languages/020-classic-visual-basic.md) | reviewed | PRO-047, CON-021 |
| 21 | [SAS](languages/021-sas.md) | reviewed | PRO-042, CON-016 |
| 22 | [Scratch](languages/022-scratch.md) | reviewed | PRO-043, CON-044 |
| 23 | [D](languages/023-d.md) | reviewed | PRO-037, CON-004 |
| 24 | [Dart](languages/024-dart.md) | reviewed | PRO-020, CON-041, CON-016 |
| 25 | [PL/SQL](languages/025-pl-sql.md) | reviewed | PRO-046, CON-016 |
| 26 | [Logo](languages/026-logo.md) | reviewed | PRO-047, CON-013 |
| 27 | [COBOL](languages/027-cobol.md) | reviewed | PRO-038, CON-021 |
| 28 | [Kotlin](languages/028-kotlin.md) | reviewed | PRO-027, CON-004 |
| 29 | [Julia](languages/029-julia.md) | reviewed | PRO-040, CON-037 |
| 30 | [ABAP](languages/030-abap.md) | reviewed | PRO-046, CON-016 |
| 31 | [Scala](languages/031-scala.md) | reviewed | PRO-002, CON-007 |
| 32 | [Transact-SQL](languages/032-transact-sql.md) | reviewed | PRO-046, CON-034 |
| 33 | [Scheme](languages/033-scheme.md) | reviewed | PRO-039, CON-017, PRO-025, PRO-022 |
| 34 | [Prolog](languages/034-prolog.md) | reviewed | PRO-010, CON-033 |
| 35 | [Ada](languages/035-ada.md) | reviewed-with-gaps | PRO-044, CON-031 |
| 36 | [Lisp](languages/036-lisp.md) | reviewed | PRO-025, CON-007 |
| 37 | [Apex](languages/037-apex.md) | reviewed-with-gaps | PRO-005, CON-016 |
| 38 | [Lua](languages/038-lua.md) | reviewed | PRO-013, CON-004, PRO-006, CON-013 |
| 39 | [Fortran](languages/039-fortran.md) | reviewed | PRO-004, CON-002 |
| 40 | [Haskell](languages/040-haskell.md) | reviewed | PRO-035, CON-036 |
| 41 | [Hack](languages/041-hack.md) | reviewed | PRO-026, CON-016 |
| 42 | [VBScript](languages/042-vbscript.md) | reviewed | PRO-047, CON-021 |
| 43 | [TypeScript](languages/043-typescript.md) | reviewed | PRO-026, CON-043, PRO-018 |
| 44 | [AWK](languages/044-awk.md) | reviewed-with-gaps | PRO-042, CON-006 |
| 45 | [ActionScript](languages/045-actionscript.md) | reviewed | PRO-031, CON-021 |
| 46 | [Tcl](languages/046-tcl.md) | reviewed | PRO-039, CON-028 |
| 47 | [Smalltalk](languages/047-smalltalk.md) | reviewed | PRO-047, CON-003 |
| 48 | [(Visual) FoxPro](languages/048-visual-foxpro.md) | reviewed | PRO-046, CON-021 |
| 49 | [Solidity](languages/049-solidity.md) | reviewed | PRO-005, CON-030 |
| 50 | [PowerShell](languages/050-powershell.md) | reviewed | PRO-028, CON-016 |
| 51 | [ABC](languages/051-abc.md) | reviewed | PRO-039, CON-014 |
| 52 | [Algol](languages/052-algol.md) | reviewed | PRO-022, CON-017 |
| 53 | [APL](languages/053-apl.md) | reviewed | PRO-004, CON-026 |
| 54 | [Bash](languages/054-bash.md) | reviewed-with-gaps | PRO-047, CON-028 |
| 55 | [Carbon](languages/055-carbon.md) | reviewed | PRO-026, CON-023 |
| 56 | [CFML](languages/056-cfml.md) | reviewed | PRO-011, CON-016 |
| 57 | [CHILL](languages/057-chill.md) | reviewed-with-gaps | PRO-034, CON-014 |
| 58 | [CLIPS](languages/058-clips.md) | reviewed | PRO-010, CON-033 |
| 59 | [Clojure](languages/059-clojure.md) | reviewed | PRO-016, CON-040, PRO-035 |
| 60 | [CLU](languages/060-clu.md) | reviewed | PRO-002, CON-014 |
| 61 | [Crystal](languages/061-crystal.md) | reviewed | PRO-017, CON-015, CON-031 |
| 62 | [Curl](languages/062-curl.md) | reviewed-with-gaps | PRO-011, CON-016 |
| 63 | [DiBOL](languages/063-dibol.md) | reviewed-with-gaps | PRO-038, CON-021 |
| 64 | [Eiffel](languages/064-eiffel.md) | reviewed | PRO-007, CON-008 |
| 65 | [Elixir](languages/065-elixir.md) | reviewed | PRO-045, CON-031 |
| 66 | [Elm](languages/066-elm.md) | reviewed | PRO-041, CON-019 |
| 67 | [Erlang](languages/067-erlang.md) | reviewed | PRO-020, CON-022 |
| 68 | [F#](languages/068-f.md) | reviewed | PRO-003, CON-004 |
| 69 | [Forth](languages/069-forth.md) | reviewed | PRO-013, CON-038 |
| 70 | [GAMS](languages/070-gams.md) | reviewed | PRO-010, CON-035 |
| 71 | [Groovy](languages/071-groovy.md) | reviewed | PRO-011, CON-024 |
| 72 | [Icon](languages/072-icon.md) | reviewed | PRO-042, CON-033 |
| 73 | [Inform](languages/073-inform.md) | reviewed | PRO-011, CON-025 |
| 74 | [Io](languages/074-io.md) | reviewed | PRO-039, CON-013 |
| 75 | [J](languages/075-j.md) | reviewed | PRO-004, CON-026 |
| 76 | [JScript](languages/076-jscript.md) | reviewed | PRO-031, CON-021 |
| 77 | [LabVIEW](languages/077-labview.md) | reviewed | PRO-009, CON-044 |
| 78 | [Ladder Logic](languages/078-ladder-logic.md) | reviewed | PRO-041, CON-039 |
| 79 | [ML](languages/079-ml.md) | reviewed | PRO-017, CON-018 |
| 80 | [Modula-2](languages/080-modula-2.md) | reviewed | PRO-018, CON-011 |
| 81 | [Mojo](languages/081-mojo.md) | reviewed | PRO-029, CON-023 |
| 82 | [MQL5](languages/082-mql5.md) | reviewed | PRO-041, CON-016 |
| 83 | [NATURAL](languages/083-natural.md) | reviewed-with-gaps | PRO-038, CON-016 |
| 84 | [Nim](languages/084-nim.md) | reviewed | PRO-006, CON-009, PRO-029, CON-004 |
| 85 | [OCaml](languages/085-ocaml.md) | reviewed | PRO-030, CON-029, PRO-017 |
| 86 | [Occam](languages/086-occam.md) | reviewed | PRO-044, CON-010 |
| 87 | [OpenCL](languages/087-opencl.md) | reviewed | PRO-008, CON-001 |
| 88 | [PL/I](languages/088-pl-i.md) | reviewed-with-gaps | PRO-038, CON-007 |
| 89 | [PureScript](languages/089-purescript.md) | reviewed | PRO-012, CON-019 |
| 90 | [Q](languages/090-q.md) | reviewed | PRO-036, CON-026 |
| 91 | [Ring](languages/091-ring.md) | reviewed | PRO-013, CON-014 |
| 92 | [RPG](languages/092-rpg.md) | reviewed-with-gaps | PRO-038, CON-016 |
| 93 | [S](languages/093-s.md) | reviewed-with-gaps | PRO-004, CON-021 |
| 94 | [SPARK](languages/094-spark.md) | reviewed | PRO-033, CON-027, PRO-007 |
| 95 | [Stata](languages/095-stata.md) | reviewed | PRO-047, CON-016 |
| 96 | [SystemVerilog](languages/096-systemverilog.md) | reviewed | PRO-007, CON-012 |
| 97 | [VHDL](languages/097-vhdl.md) | reviewed | PRO-009, CON-012 |
| 98 | [Wolfram](languages/098-wolfram.md) | reviewed | PRO-010, CON-017 |
| 99 | [X++](languages/099-x.md) | reviewed | PRO-046, CON-016 |
| 100 | [Zig](languages/100-zig.md) | reviewed | PRO-014, CON-032, PRO-019, CON-042 |

## Unresolved evidence and experiments

Full original CHILL and DiBOL semantic verification, original S normative material, and deeper Curl implementation evidence remain open. Some publisher pages were blocked and reviewed through web extracts; see data/web-evidence.json. No historical compiler was inferred to support current Wasm. All 100 entries retain unrun quantitative and agent experiments. These gaps constrain adoption claims, not inventory coverage.
