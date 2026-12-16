"""Inspect native workers through their actual export roots."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

CORE = Path(__file__).resolve().parents[2]
BIN = CORE / ".lake/build/bin"
PCM = CORE / "tests/fixtures/media/pcm.vive"
HOSTS = CORE / "tests/integration/checked_optimizer/hosts.vive"
DUAL = CORE / "bench/hash-bound/dual.vive"
TRANSFERS = CORE / "tests/integration/ordered_loops/transfers.vive"
PLANAR = CORE / "tests/fixtures/media/planar.vive"


def report(binary, source, root, instance, target, *options):
    worker = [] if instance is None else ["--proc", instance]
    run = subprocess.run([binary / "vive", "loops", source, root, *worker,
                          "--target", target, "--json", *options], capture_output=True, text=True)
    return run.returncode, json.loads(run.stdout)


def selected(binary, file, name, *, linked=False):
    status, data = report(binary, file, name, None if linked else name, "c")
    assert status == 0, data
    return [o for p in data["profiles"] for o in p["plan"]["offers"]
            if o["disposition"] == "selected"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=BIN)
    binary = parser.parse_args().bin_dir
    status, pcm = report(binary, PCM, "pcm_packet", "pcm_16_ll", "c")
    assert status == 0 and "pcm_packet" in pcm["preparedInstances"]
    workers = [profile["plan"] for profile in pcm["profiles"]]
    assert workers and all(p["source"] == "pcm_16_ll" for p in pcm["profiles"])
    aliases = {s["symbol"]: s["source"] for s in pcm["sourceInstances"]}
    assert all(aliases[w["instance"]] == "pcm_16_ll" for w in workers)
    assert any(o["disposition"] == "selected" for w in workers for o in w["offers"])

    with TemporaryDirectory() as tmp:
        for name, offset in (("alpha", 11), ("beta", 15)):
            (Path(tmp) / f"{name}.vive").write_text(
                f"pub domain W = 0..=99\npub fn compute(x:W):W => {offset} + x\n")
        source = Path(tmp) / "caller.vive"
        source.write_text("import alpha as a\nimport beta as b\npub fn caller(x:word):word\n"
                          "  first := word(a.compute(a.W(x))?)\n  return first +% word(b.compute(b.W(x))?)\n")
        status, shared = report(binary, source, "caller", "compute", "c")
        assert status == 0 and {p["source"] for p in shared["profiles"]} == {"compute"}, shared
        workers = [s["symbol"] for s in shared["sourceInstances"] if s["source"] == "compute"]
        assert len(set(workers)) == 2
        for worker in workers:
            status, exact = report(binary, source, "caller", worker, "c")
            assert status == 0 and {p["plan"]["instance"] for p in exact["profiles"]} == {worker}

        # Duplicating the helper pays only when the fitted view is independent.
        strip = Path(tmp) / "strip.vive"
        for target in ("notes", "dst"):
            strip.write_text("fn channel(src:bytes, edit edits:mutbytes, i:word):word\n"
                             "  edits[i] = i + 47\n"
                             "  return (src.u24be[@3*i] / (i + 1)) & 255\n"
                             "pub fn strip(src:bytes, edit dst notes:mutbytes, start:word)\n"
                             "  pos := start\n  for i in ..16\n"
                             f"    value := channel(src, edit {target}, i)?\n"
                             "    dst[pos] = value\n    pos = pos +% 1\n")
            assert bool(selected(binary, strip, "strip")) == (target == "notes")

        # The backedge reads the predecessor returned on either reply.
        fold = Path(tmp) / "fold.vive"
        for refused, step in (("fail", -1), ("index = 0\n    fail", None)):
            fold.write_text(f"""fn record_step(edit sum index:word)
  if index == 2
    {refused}
  sum +%= index

pub fn fold(n:word) -> result:word
  result = 0
  j := n
  while j > 0
    previous := j -% 1
    invoke record_step result previous either
    j = previous
""")
            status, plan = report(binary, fold, "fold", "fold", "c")
            assert status == 0, plan
            trip = plan["profiles"][0]["plan"]["regions"][0]["facts"]["trip"]
            assert (trip and trip["step"]) == step, trip

        steps = 65_536
        fold.write_text("pub proc fold in n:word result?:word ok = result err =\n"
                        "  locals i:word\n  set i 0\nnext:\n  lt i n else done\n" +
                        "  add i i 1\n" * steps + "  jump next\ndone:\n  set result i\n  return ok\nend\n")
        status, plan = report(binary, fold, "fold", "fold", "c")
        assert status == 0, plan
        trip = plan["profiles"][0]["plan"]["regions"][0]["facts"]["trip"]
        assert trip["step"] == steps, trip

        # The invariant's first use precedes its definition in source order.
        # Its value also feeds a packed store and a worker call.
        fold.write_text("""pub proc fold in data:mutbytes mode:word n:word result?:word ok = result err =
  locals i:word j:word x:word y:word z:word
  set i 0
  set z mode
next:
  lt i n else done
  jump update
read:
  le z 18446744073709551614 ?
  add j z i
  bytes.read x data j u16le ?
  bytes.read y data i u16le ?
  xor x x y
  xor x x z
  and x x 255
  bytes.write data i u16le x ?
  add i i 2
  jump next
update:
  set z mode
""" + "  add z z 1\n" * steps + """  jump read
done:
  call last z result ?
  return ok
end
proc last in z:word result?:word ok = result err =
  set result z
  return ok
end
""")
        status, plan = report(binary, fold, "fold", "fold", "c")
        assert status == 0, plan
        facts = plan["profiles"][0]["plan"]["regions"][0]["facts"]
        assert (facts["trip"]["kind"], facts["trip"]["step"]) == ("upper", 2), facts
        assert any(s["access"] == "write" and s["step"] == 2 for s in facts["spans"])

        # A group never fits if every path to the reduction reads a short field.
        for width, depth in ((3, steps), (64, 2)):
            choices = "".join(f"  eq mode {i} else next{i}\n"
                              f"  view.project part rows {i} tags ?\nnext{i}:\n"
                              for i in range(1, depth + 1))
            fold.write_text(f"""pub record Row repr C tags:array<u8,{width}> derive copy forget
pub proc fold in data:bytes mode:word n:word result?:word ok = result err =
  locals rows:view<Row> part:bytes i:word x:word sum:word limit:word
  view.open rows data 0 n ?
  view.project part rows 0 tags ?
{choices}  bytes.len limit part
  set i 0
  set sum 0
next:
  lt i limit else done
  bytes.load x part i ?
  add sum sum x
  add i i 1
  jump next
done:
  set result sum
  return ok
end
""")
            offers = selected(binary, fold, "fold")
            assert any(o["kind"] == "lanes" for o in offers) == (width == 64), offers

        # An unused declaration with the same spelling cannot own a generated worker.
        body = "pub proc digest in x:word h?:word ok = h err =\n  value.hash h x\n  return ok\nend\n"
        source.write_text(body)
        status, plain = report(binary, source, "digest", "digest", "c")
        assert status == 0, plain
        helper = next(s["symbol"] for s in plain["sourceInstances"] if s["source"] is None)
        source.write_text(body + f"proc {helper} in x:word ok = err =\n  return ok\nend\n")
        status, collision = report(binary, source, "digest", helper, "c")
        assert status == 0 and collision["sourceInstances"] == plain["sourceInstances"], collision

    studies = CORE.parent / "benchmarks/studies"
    for path, proc, kind in [
        (studies / "surface/crc32/bit_steps.vive", "update_bits", "linearFold"),
        (studies / "core/scoped_history/records/source/root_partial.vive", "root_partial", "record"),
    ]:
        status, data = report(binary, path, proc, proc, "c")
        assert status == 0
        offer, = [o for profile in data["profiles"] for o in profile["plan"]["offers"]
                  if o["kind"] == kind and o["disposition"] == "selected"]
        assert offer["readView"] and offer["publishes"]
        assert offer["fallback"] == {"mode": "scalar", "entry": offer["entry"]}
        if kind == "linearFold":
            assert offer["exit"]["mode"] == "complete"
        else:
            assert offer["shortRow"] == offer["fallback"]

    rows = CORE.parent / "benchmarks/cases/ports/ffmpeg/video/sobel_rows/rows.vive"
    status, sobel = report(binary, rows, "sobel_icl", "sobel_row", "c")
    assert status == 0
    status, planar = report(binary, PLANAR, "planar_band", "planar_direct", "c")
    assert status == 0
    for worker in (sobel, planar):
        assert any(o["kind"] == "lanes" and o["disposition"] == "selected"
                   for profile in worker["profiles"] for o in profile["plan"]["offers"])

    # A group's widely spaced reads touch different rows. Tiling the
    # rectangle can read and write contiguous runs in both directions.
    rgba = CORE.parent / "benchmarks/cases/ports/ffmpeg/video/transpose/rgba.vive"
    assert any(o.get("tiling", {}).get("shuffleTile") for o in selected(binary, rgba, "transpose_rgba"))

    with TemporaryDirectory() as tmp:
        maps = Path(tmp) / "maps.vive"
        maps.write_text("""proc mix in sample:word bias:word ok = err =
  xor sample sample bias
  return ok
end
pub map widen u8 u16be mix with word
pub map swap u16le u16be mix with word
""")
        for root, identity in [("widen", False), ("swap", True)]:
            offer, = selected(binary, maps, root)
            assert ("identity arm" in offer["recipe"]) == identity
            assert ("identity arm requires context = 0" in offer["guards"]) == identity

        rows = Path(tmp) / "rows.vive"
        # Only the second mode permits reversing iterations on this view.
        rows.write_text("""places: word
arithmetic wrapping
pub fn trial(edit data:mutbytes, rows cols mode:word)
  for row in ..rows
    for col in ..cols
      i := 16 * col + row
      if mode == 0
        data.u8[@i] = data.u8[@16 * row + col]
      else
        data.u8[@i] = mode
""")
        status, result = report(binary, rows, "trial", None, "c")
        assert status == 0, result
        profile, = result["profiles"]
        offer, = (o for o in profile["plan"]["offers"] if o["kind"] == "affine")
        assessment, = profile["affineAssessments"]
        assert assessment["preferred"] == offer["recipe"] == "interchange"
        assert assessment["interchangeProved"] and "mode == 1" in offer["guards"]
        assert [3, 1] in assessment["domain"]["fixedInputs"]

        # All rows are edge strips. A single rectangle preflight still wins.
        rows.write_text("""places: word
arithmetic wrapping
pub fn permute(src:bytes, edit dst:mutbytes)
  for x in ..7
    for y in ..13
      dst.u32le[@64*x + 4*y] = src.u32le[@28*y + 4*x]
""")
        assert any(o["kind"] == "affine" for o in selected(binary, rows, "permute"))
        # An unselected helper arm can loop. The comparison still has
        # a forward join when the caller selects minimum.
        rows.write_text("""places: word
fn combine(which a b):word
  if which == 0
    i := a
    while i > b
      i >>= 1
    return i
  if which == 1 return if b < a then b else a
  fail
pub fn minimum(edit bank:mutbytes, src dst limit how):word
  state := 65535
  for i in ..limit
    x := bank.u16le[@src +% 2 *% i]
    if i == 0 then state = x
    else state = combine(how state x)?
    bank.u16le[@dst +% 2 *% i] = state & 65535
  return state
""")
        assert any(o["kind"] == "lanes" for o in selected(binary, rows, "minimum"))
        # A separate indirect lookup does not invalidate the row bounds.
        for guard in ("", "  guard src.len == 288, dst.len == 144, lut.len == 256"):
            rows.write_text(f"""places: word
arithmetic wrapping
fn difference(a b):word => a ^ b
pub fn combine(src lut:bytes, edit dst:mutbytes)
{guard}
  for row in ..3
    for i in ..12
      from := row * 96 + 4 * i
      to := row * 48 + 4 * i
      value := src.u32le[@from]
      key := (value >> 24) | word((value & 255) != 0)
      dst.u32le[@to] = difference(lut[key], src.u32le[@from + 48])?
""")
            clipped = any(o["kind"] == "lanes" for o in selected(binary, rows, "combine"))
            assert clipped == (guard == "")

    source = CORE / "tests/integration/typed_lanes/maps.vive"
    for path, entry, proc, recipe, *options in [
        (TRANSFERS, "append_runs", "append_runs", "bulk buffer append"),
        (TRANSFERS, "append_runs", "push_until", "typed range fill"),
        (TRANSFERS, "append_slice", "copy_until", "typed range copy"),
        (TRANSFERS, "repeat_slice", "repeat_until", "typed range fill"),
        (source, "sum_u32le", "sum_u32le", "fitted strided map"),
        (source, "subtract_broadcast", "subtract_broadcast", "fitted floating-point map"),
        (CORE / "tests/integration/ambient_f32/rows.vive", "row_cells", "row_cells",
         "fitted floating-point map", "--trust-foreign-module", CORE / "std/ambient_f32.vive"),
        (source, "sum_u64le", "sum_u64le", "grouped lanes"),
        (CORE / "std/int32_rows.vive", "convert_int32_inplace", "clamp_int32_6",
         "invariant selection of fitted maps"),
    ]:
        status, data = report(binary, path, entry, proc, "c", *options)
        assert status == 0 and any(o["disposition"] == "selected" and o["recipe"] == recipe
                                   for p in data["profiles"] for o in p["plan"]["offers"])

    # Each entry to the inner loop checks both spans around an effectful call.
    status, spans = report(binary, TRANSFERS, "observe_spans", "shared_spans", "c")
    assert status == 0
    preflights = [(p, o["preflight"]) for p in spans["profiles"] for o in p["plan"]["offers"]
                  if o["kind"] == "ordered" and o["disposition"] == "selected" and o.get("preflight")]
    assert preflights
    for profile, preflight in preflights:
        region = next(r for r in profile["plan"]["regions"] if r["header"] == preflight["entry"])
        # span_gate writes through its trace argument without changing either extent.
        assert "trace" in region["facts"]["effects"]["continuing"]["writes"]
        assert all(span["stableExtent"] for span in region["facts"]["spans"])
        sites = preflight["sites"]
        assert sorted((s["view"], s["access"], s["width"]) for s in sites) == [
            ("dst", "write", 1), ("src", "read", 1)]
        assert all(s["edges"][1] in region["exits"] and s["edges"][0]["edge"] == f"^{s['pc']}.ok" for s in sites)
        ordinary = {f["pc"]: f["ordinary"] for f in profile["baseAccessFacts"]}
        assert {s["pc"] for s in sites} == {s["pc"] for s in region["facts"]["spans"] if not ordinary[s["pc"]]}

    # The entering counter can vary. Its absolute endpoint covers every mark.
    marks = selected(binary, TRANSFERS, "mark_records")
    assert any("extent(data) covers 0 + 4 * stop" in guard
               for o in marks if o["recipe"] == "bulk fill" for guard in o["guards"])

    for path, proc in [(TRANSFERS, "scatter"), (source, "mark_rows")]:
        status, data = report(binary, path, proc, proc, "c")
        assert status == 0 and any(o["kind"] == "counted" and o["disposition"] == "selected"
                                   for p in data["profiles"] for o in p["plan"]["offers"]), proc

    status, scatter = report(binary, source, "scatter", "scatter", "c")
    assert status == 0
    output = next(o["laneOutput"] for p in scatter["profiles"] for o in p["plan"]["offers"]
                  if o["kind"] == "lanes" and o["disposition"] == "selected")
    assert (output["offset"], output["width"], output["scale"]) == (1, 5, 8)
    assert [(f["offset"], f["layout"]) for f in output["fields"]] == [(4, "u16be"), (1, "u8")]
    read, = output["separation"]
    assert (read["view"], read["rule"]) == ("src", "admittedLoans")

    source = CORE / "tests/integration/ambient_region/integers.vive"
    for root, leaf, eligible in [("integer_projection", "project", True), ("signed_samples", "signed_sample", False)]:
        status, run = report(binary, source, root, root, "c")
        assert status == 0
        region = run["profiles"][0]["arithmeticRegion"]
        assert region["eligible"] == eligible
        site, = [s for s in region["sites"] if leaf in s["operation"].split()]
        assert source.name in site["location"] and site["reason"]

    instance = "policy_find<word,word,RotateBuilder>"
    status, dual = report(binary, DUAL, "simultaneous_history", instance, "c")
    assert status == 0 and {p["source"] for p in dual["profiles"]} == {instance}
    assert {i["typeArguments"][-1] for i in dual["sourceInstances"] if i["source"] == "policy_find"} == {
        "RotateBuilder", "ConstantBuilder"}

    status, scan = report(binary, HOSTS, "scan_status", "scan_status", "c")
    assert status == 0 and scan["profiles"][0]["plan"]["regions"]
    status, missing = report(binary, HOSTS, "scan_status", "guarded", "c")
    assert status and missing["status"] == "missing-instance"
    assert "guarded" not in missing["preparedInstances"]

    print("Loop reports followed the native export roots, selections and admission.")


if __name__ == "__main__":
    main()
