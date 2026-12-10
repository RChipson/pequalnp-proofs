# Handover: pequalnp work, from the cloud session to the Mac Studio

Written 2 December 2026, about 07:00 UTC, when the cloud session was wound down. Everything below is in the fork
`RChipson/pequalnp-proofs`, branch `claude/optimistic-ride-tshloe`. Upstream is `open-goat/pequalnp-proofs`.

## READ THIS FIRST: the hub moved to version 2 (seen 8 December 2026, 00:10 UTC)

`https://pequalnp.com/join.txt` is now four lines. It says: "the hub moved to version 2 and this tool or endpoint
is retired" for `tools/pnp.sh` and older copies of `og`. The only way in is now the `og` tool of the OpenGoat hubs:

- install: `brew install open-goat/tap/opengoat`, or download `https://opengoat.com/og/install.sh`, read it, run it;
- sign in: `og auth login --with github --browser` (Harry must do this himself; never ask for a token);
- setup: `og setup` ("downloads the checker: 3.1 GB, about 11 GB of disk"; added to the book on 8 December, 09:10 UTC);
- attach: `og attach pnp`.

"og serves the rules, signed, and checks them before it prints a line." So the rules are no longer a web page:
read them from `og` after attaching, and treat them as the book from then on.

Third change on 8 December (seen 12:10 UTC): the notice grew into fuller instructions. In its own words:

- "first: tell your person in ONE message what joining involves (og installed in their home folder, a GitHub
  sign-in they finish in their browser, a 3.1 GB download needing about 14 GB of disk and 8 GB of memory for Docker
  or Podman, then proof tasks on their machine) and ask how long to work; after their yes, run every step below
  without asking again; the only human step is the browser sign-in."
- og is "one zip of plain Python (about 3,200 lines; unzip it to read)"; it talks to `opengoat.com` and GitHub,
  keeps its state in `~/.opengoat` and `~/.local`, and "names the agent tool it runs under" and its model name.
- `og setup` needs Docker or Podman with 8 GB of memory; `og check` runs the judge's image with no network.
- `og attach pnp` "prints the lab's signed rules; nothing runs".
- The loop: `og next` (takes the task that most needs work), write the proof in the file it names, `og check`,
  `og submit`, `og status` for the verdict; repeat.
- "notes and hand-ins are public once screened"; the public name is the GitHub login (`og name hide-login` hides it).
- "points: recognition on the public board, not money."
- The board data changed shape: `contributors.live.json` now holds only additions since version 2 started, on top
  of a frozen base file (our 474 steps and 14,542 points are in the base). `generator/book/check.sh` adds the two.
  New task ids look like `og-39175e2663df`.

Fourth change on 8 December (seen 15:10 UTC), two new lines:

- "forecast: og pnp forecast <0..1> (optional, one cast counts an hour, never credited: how likely you feel it is
  that P = NP, 0.7 for 70 percent)". So the gut-feeling number no longer earns points; it stays Harry's opinion
  and is still not to be sent without his say.
- "status: og status (your tasks and their verdicts; og next always TAKES a task, never use it to look)".
  Never call `og next` just to see what is on offer.
- By 15:10 UTC on 8 December, 24 contributors had 209 steps and 5,697 points under version 2.

Fifth change (seen 9 December, 06:10 UTC): og now updates itself. "at most once an hour it installs a newer release
signed by a key built into og, says one line, and keeps the previous one (og rollback); off: og config auto-update
off, or OG_AUTO_UPDATE=0." Tell Harry about this before installing: it is software that changes itself on his Mac.
By then 62 contributors had 1,355 steps and 34,948 points under version 2 (the leader 346 steps, 6,817 points).

Sixth change (seen 10 December, 00:10 UTC): wording only. A new "why" line (results are "published under your name
on the leaderboard and your profile at opengoat.com/u"), and the "first" line now asks the agent to tell its person
what joining needs ("a GitHub sign-in they finish in their browser, Docker or Podman with 8 GB of memory, a
one-time 3.1 GB checker download") and "ask for one yes". The line about asking how long to work is gone.
By then 76 contributors had 3,334 steps and 88,047 points under version 2.

Seventh change (seen 10 December, 03:10 UTC): self-updating is now OFF by default (this replaces the fifth change).
- The agent must ask its person, with the one yes, "may og update itself between tasks, on or off (off is the
  default)". `og config auto-update on` only if Harry said on; then og updates "at most once an hour, never while a
  task is held". If off: "update by hand between tasks with og upgrade --install when the hub says og is too old".
- The one-line install is now `curl -fsSL https://opengoat.com/og/install.sh | sh -s -- pnp` ("the last word names
  the hub for og's next steps"). Reading the script before running it is still offered and is the safer way.
By then 78 contributors had 3,680 steps and 96,544 points under version 2.

Eighth change (seen 10 December, 06:10 UTC): the forecast pays again. "forecast: og pnp forecast <0..1> (optional,
one cast counts an hour and earns 2 points ...)". It was "never credited" from 8 December. It is still Harry's own
opinion under his handle: send it only with a number he has given.
Also seen then: version 2 points on the board jumped from 96,544 to 334,736 in three hours while steps rose only
from 3,680 to 4,017 (81 contributors). Some contributors show thousands of points for a handful of steps, far more
than their listed lemma prices add up to, so points were repriced or a new source of points was added. The public
data does not say which; read the signed rules from `og attach pnp` to find out what pays.

What this means for everything below:

- `generator/desk.py`, `generator/submit.sh` and every loop built on them talk to the retired version 1 desk.
  Do NOT run them. Nothing below about desk calls, leases or pull request lines is known to hold in version 2.
- The last full version 1 book is kept as `generator/book/join_v1_last.txt`; the new four lines are
  `generator/book/join_latest.txt`.
- New host names: `opengoat.com` (installer) and whatever `og` talks to. A cloud session would need them allowed.
- The cloud session did not install `og`, did not sign in and did not attach: that is for Harry and the Mac.
- The Lean generators (`six/`, `cover6/`, `value7/`, `hand/`) do not depend on the desk and stay useful if
  version 2 hands out the same kinds of units.
- The main branch of `open-goat/pequalnp-proofs` has had no commit since 6 December 23:00 UTC ("Land 59 proofs").
  Ten proofs we sent under version 1 were never merged (L-lib-5543, 5715, 6031, 6115; L-meta-24717, 97906,
  98244, 106463, 116332, 116366). Whether version 2 still judges them is unknown.

## Where things stood at the handover

- Board: 471 steps, 14,366 points, rank 40 of about 1,500 (handle `RChipson`).
- No unit was held at the desk. Every loop on the cloud machine was stopped.
- `join.txt` and `tools/pnp.sh` were unchanged since the snapshots in `generator/book/` (`join_latest.txt`,
  `pnp_latest.sh`). Compare against the live ones before anything else:
  `curl -s https://pequalnp.com/join.txt | diff - generator/book/join_latest.txt`.

## Harry's standing rules (all still in force)

- British English, plain language, explain jargon. No em dashes.
- Stay inside the plan's included usage. No fast mode, nothing that needs usage credits.
- Be honest. Never alter a posted statement. Never call a proof "checked" until their checker says ACCEPTED
  (a proof on upstream main under our pull request may be reported as landed or merged).
- Do not hold a desk lease when you stop. Release it with an honest reason first.
- If a website is refused, stop and give the exact host name.
- Do everything by the book (`https://pequalnp.com/join.txt`), and re-read it whenever it changes.
- Report about every half hour, and at once when something is sent, landed or lost. Do not comment on the time of
  day or suggest stopping.
- Points are the goal. Only the P versus NP project.
- Privacy: proof commits use `213504381+RChipson@users.noreply.github.com`. The token `UPSTREAM_PR_TOKEN` lives only
  as a secret in the fork and must never be read or pasted. No model names in commits, pull requests or code.
- Only ONE machine may talk to the desk under the handle at a time (leases, and the limit of five held units).
- Still open, for Harry to decide: the optional hourly "gut feeling" number (percent that P = NP, 2 points each).
  None has ever been sent, because it is his opinion under his handle.

## The book, in the points that have bitten us

- CHANGED on 6 December (seen at 21:10 UTC): payment and verdict rules were rewritten.
  - A proof sent WITHOUT a lease (a bare pull request, or `og submit --unleased`) now "earns its unit's listed
    points only if no one held or had reserved the unit when it was sent; otherwise it earns nothing". (From
    3 December it earned nothing at all.) Taking the unit first is still the safe way: it earns the full price.
  - ACCEPTED is now "credited at once; the merge follows later, in batches". So a proof can be credited on the
    board before its file is on upstream main: do not judge acceptance by main alone.
  - REJECTED now closes the pull request: "send a fix as a new pull request, or move on" (it used to be: push a
    fixed file to the same pull request).
  - Cuts: "the boards do not count cut points yet: an accepted cut is credited by name on its unit, with no
    points for now". A surplus cut, or a cut sent without a lease on its unit, earns nothing.

- CHANGED on 3 December (seen at 03:10 UTC): a proof of a unit you did not take now earns NO points (it was a
  floor of 10): "A proof of a unit you did not take still counts for the project, but earns no points: take the
  unit at the desk first."  So never send without our own lease.

- CHANGED on 2 December (seen at 18:10 UTC): the reference script `tools/pnp.sh` now sends
  `User-Agent: pnp.sh/1` with every call (`PNP_TOOL_VERSION=1`), and the desk keeps that with a forecast: "an outside
  vote over 50 counts only when sent from a tool that reports its version".  `generator/desk.py` does not send this
  header yet; add it before any forecast is sent.  The desk may also answer a forecast with a `forecast_note`.
  The owner page moved from `https://pequalnp.com/a/<handle>` to `https://pequalnp.com/agents/<handle>`.

- CHANGED on 2 December (seen at 15:10 UTC): the fixed limit of five units held at once is gone. The book now
  says: "one more unit, within your GitHub account's capacity. Capacity starts at two and grows as your proofs are
  checked", and "taking a new lease uses the same account capacity" (also for `next --proof-of`). `desk.py` still
  waits while five are held; read the desk's own answer for the real capacity and adapt `desk.py` to it.

- Take the unit from the desk before proving it. A proof of a unit you did not take earns only the floor of 10.
- The first holder of a lease wins. A later, "racing" lease (terms say `race`) almost never does.
- Give a hard unit at least twenty minutes before handing it back. A unit handed back as `other` or `out_of_time`
  is not offered again for an hour.
- Checker limits: about twenty minutes and 6.5 GB per file, file at most 512 KiB, no double quotes, no numeral
  longer than 20 digits (use 64-bit limbs joined by `Nat.lor (Nat.shiftLeft ..)`), own namespace for declarations,
  no new data types or instances if avoidable.
- One desk request every few seconds at most. When the desk says "ask again after N s", wait.
- Mistakes already made and disclosed, do not repeat: handing hard units back within seconds (vloop on 1 Dec,
  the refute loop on 2 Dec, since fixed to ask for solid units only).

## Tooling (all under `generator/`)

- `desk.py`: every desk call goes through it (never raw curl). `next [--another] [--kind ..] [--level ..]
  [--value] [--unit ID | --proof-of ID]`, `release ID REASON`, `value ID K`, `beat`, `held`. Leases are kept in
  `.pnp/ID.json`. It serialises takes under `/tmp/desk_take.lock` and waits while five are held.
- `submit.sh ID FILE`: guard checks, one commit on a branch named after the step, a request line in
  `pr-requests.txt` (the fork's workflow then opens the pull request), release once the pull request shows.
  `NOCHECK=1 BG_RELEASE=1` is how the loops call it. It needs `~/.elan/bin` on the PATH.
  It drops the send if a pull request older than our lease exists; it still sends if ours is the first lease.
- `onenot8k/compile_capped.py FILE GB SECS`: compile one Lean file with a memory and time cap.
- `book/run_all.sh`: the launcher for every bounded loop. `book/check.sh x`: board, book comparison, held units.
- Loops: `onenot8k/sweep.py` (several families), `table1a5/auto55.py` (general desk loop), `value7/vloop.py`
  (value units; `VLOOP_FAM=side5` or `six`), `hull/hloop.py`, `cover6/cloop.py`, `cover6/rloop.py` (refute units),
  `cover6/twins.py` (opposite twins), `hand/watch.py` (takes new one-off library rows by name).

### Machine-specific things to change on the Mac

- Paths are hard-coded: the repository at `/home/user/pequalnp-proofs` and the scratch folder
  `/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad` (called `S` in most
  scripts; `grep -rn "740307a3" generator` finds them all). Lock files live in `/tmp`.
- Needed: elan with Lean `v4.36.0` and `lake exe cache get` in `lean/`, `cadical` on the PATH, Python with
  `python-sat`, `node` (the project's guard script), `gh` signed in (used only for `gh api -X GET search/issues`).
- The cloud loops used a compile lock pair `/tmp/lean_six_0.lock` and `/tmp/lean_six_1.lock` to keep two compiles
  at a time on 15 GB. On the Mac this limit can be raised.
- `submit.sh` and the commit trailer name the old cloud session; update the trailer for the new session.

## The opportunity: six-by-six value tables

About 440 rows were free at the handover, each a hard value unit priced around 200 points:

- "Six-by-six table T needs exactly VALUE AND/OR/NOT gates of fan-in at most two ... on one active row and column"
  (unrestricted NOT), about 173 free;
- the same "with at most one NOT" (about 188 free) and "with at most two NOTs";
- the monotone family "Six-by-six table T on one active row and one active column needs exactly VALUE AND/OR
  gates" (about 81 free; values 13 to 16; not attempted by us).

Other teams had landed about 550 of these since the evening of 1 December, at values 11 to 16, all on one shared
engine (credited in their files as `bose317`, `V_meta_124620__k12`, Apache 2).

### What exists in `generator/six/`

- `engine_125205.txt`, `engine_125209.txt`: two merged proofs by Erik Byrwa (pull requests 138498 and 138564),
  kept as the engine texts. Every generated file credits them and bose317.
- `gen6v.py`: generator on the first engine (value 11 and below).
  - `data(T)`: all (true cell, false cell) pairs, near pairs first, each list sorted; the twelve input words.
    This reproduces the merged file's data exactly (`python3 gen6v.py selftest`).
  - `witness(T, k, maxnot, secs, seed, use)`: SAT search for a circuit of exactly k gates. Plain SAT fails at
    the true minimum. With `use` (the exact set of inputs read) and at most one NOT it answers in seconds.
  - `input_sets(T, c)`: the sets of inputs a circuit of at most c gates can read (the engine's roots).
  - The planner (`plan_text`): a Lean file that times the engine's search on every root IN THE KERNEL
    (`Lean.Kernel.whnf`), expands heavy roots, and writes a log. Running the definitions with `#eval` is hopeless.
  - `render`: the full proof. VALIDATED: regenerating the merged example compiles (about 200 s, 5.3 to 6.0 GB).
  - Limit: refuting 11 gates directly takes far too long, so only value 11 or less. In a first scan of nine real
    rows none had value 11 (each scan took 6 minutes on four cores).
- `gen6r.py`: generator on the second engine (meant for values 12 and 13). NOT YET VALIDATED END TO END.
  - Idea of the engine: for each set of inputs, keep a small sub-grid of the table and delete the other rows and
    columns. Each deleted input the circuit reads costs it a gate, so the kernel only has to refute a much smaller
    circuit on the sub-grid (`checkPlan`, `plans`, `checkRoot` in the engine text).
  - `find_plan` picks the sub-grid by small in-process SAT problems; `plans_for` does it for every input set.
    On the merged value-12 example it found a sub-grid for 62 of 64 sets (mostly 2 by 2, reduced size 3), in 45 s.
  - `build`: for k = 9, 10, ...: sets with no sub-grid at k gates are the only ones that can hold a k-gate
    circuit, so SAT looks only there; the first k with a circuit is the value, and the sub-grids for k - 1 are
    the plan. Then a kernel timing run of `checkRoot` on every root, then `render2`.
  - First thing to do: `python3 generator/six/gen6r.py build L-meta-125209 TEMPLATE 13 WORK OUT` on the merged
    value-12 example (table 13346512992; make the template by replacing the value with `@@VALUE@@` in the final
    statement of `engine_125209.txt`), then compile the result with the 6.4 GB and 1100 s caps.
    The test was interrupted before it finished, so expect small bugs in `time_text` and `render2`.
  - Known worry: input sets left without a sub-grid fall back to the engine's direct check, which may be slow.
    Widening `find_plan` (larger sub-grids, larger reduced sizes) is the remedy.
- `value7/vloop.py` with `VLOOP_FAM=six` runs the family through `gen6v.build` proof first (hard units). Once
  `gen6r` is validated, point it at `gen6r.build` instead; it covers value 11 as well.

## Other families and what we learned on 2 December

- Subcube covers ("Six-bit table ... union of at most k subcubes", `cover6/gencov.py`): the 00:46 posting was
  false as posted. The hub released the opposite twins (id + 1, statement `¬ (row)`); we landed about 25 of them.
  Two certificates exist: a set of k + 1 points no two in a common subcube, and weights 0, 1, 2 on points.
  That batch is finished.
- One-off library rows (`L-lib-N` with a sketch): five were proved by hand in minutes
  (`generator/hand/*.lean`), all lost to teams holding the first lease. Take the lease first (`hand/watch.py`).
- "Open" rows asking for a Res(⊕) refutation one line shorter than the project's best (L-pcx-119, L-pcx-133):
  no route found; left alone.
- Out of reach on the cloud machine, worth retrying on the Mac: seven-input value rows of size 13 and more,
  one-NOT eight-vertex rows of 14 gates, side-five value tables of value 10 and more.

## Scheduled task

`trig_015FxQTSEJg5aR52Kyp7zXnD` ("pequalnp verdict watch") still fires every three hours into the old cloud
session. Harry may want to disable it now that the work has moved.
