# Pure outcome matching before task launch

Feature `adbb24b32` qualifies at receiver `c3a569224`: 12 Reference / 32 native
observations, all 48 target commands and saved runner/supervisor exits 0.
The six manually authored cases and two native-only controls are frozen at
`9a406686f`. They were authored independently without compiler outputs, but
frozen after implementation work; they are not preimplementation registration.
[Qualification](QUALIFIED.json).

Result record payloads retain saved snapshots after local replacement; named
outcome branches select outer capture values. Successful public results are
12, 17 and 15. Ordinary setup Err0 is matched data and leads to Ok17. Literal
packet phase vectors are checked against actual pthread observations: setup traps
make no launch attempt, worker/tail traps launch and join, valid setup EAGAIN
attempts once, and an armed refusal cannot replace an earlier setup trap.
Private helper/match/foreground call counts remain unobserved.

The historical outcome-capture packet stays byte-exact; its match refusal is
explicitly promoted in a separate positive regression. All 109 focused methods
pass normal and optimized Python. One initial development edit mistakenly called
add on an immutable allowed-node set; its failed receipt is preserved, followed
by the corrected union. Prelude propagation/early return and wider capabilities
remain excluded. No Core operation, ABI or source-lock change. Six owned ELF
products retired after use; no Rust outputs. Raw release retention is pending;
no full-suite, native theorem or performance/whole-agent token claim follows.
