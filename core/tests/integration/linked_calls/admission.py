"""Check worker argument partitions, named grants, signatures and imports."""
import json

from client import FIXTURES, ROOT, TOOLS, VIVE, reject, replay, run


def worker_cuts(path):
    # Names in either partition retain their lexical identity through lowering.
    ordinary = """proc inc in n:word out?:word ok n out err n
  add out n 1
  return ok
end"""
    probe = """frame Inputs with:word else:word
{worker}
proc keep in v:word ok v err v
  return ok
end
pub proc probe in tag:word with:word else ok else err - !{{spawn}}
  {statement}
done: drop tag
  drop with
  return ok
bad: cleanup
  return err
end
"""
    for statement in ("dispatch tag in inc with with else -> done bad",
                      "parallel inc %Inputs | keep -> done bad bad bad bad",
                      "fork keep inc tag -> done bad"):
        path.write_text(probe.format(worker=ordinary, statement=statement))
        assert json.loads(run(VIVE, "run", path, "probe", "0", "20")) == {"status": "ok", "result": 21}

    for cut in ("dispatch {k} in inc with {a} {b}", "fork inc keep {a} {b}"):
        fragment = "fragment Cut syntax k syntax a syntax b syntax yes syntax no\n  " + cut + " -> {yes} {no}"
        source = probe.format(worker=ordinary + "\n" + fragment, statement="expand Cut tag with else done bad")
        path.write_text(source)
        assert json.loads(run(VIVE, "run", path, "probe", "0", "20"))["result"] == 21
        path.write_text(source.replace("{b}", "else"))
        reject(path, "fragment needs an input for 'else'")
        path.write_text(source.replace("{yes}", "done"))
        reject(path, "pass the caller label 'done'")

    # A worker or fork operand named else still constrains the vacant result.
    mark = """proc else in n:word out?:bool ok n out err n
  bool-set out true
  return ok
end"""
    for slot, op in (("else", "fork else keep"), ("flag", "call else")):
        statement = f"{op} with {slot} -> done bad"
        path.write_text(probe.replace("else", slot).format(worker=mark, statement=statement))
        assert json.loads(run(VIVE, "run", path, "probe", "0", "20")) == {"status": "ok", "result": 1}

    # The native provider also names its own formals with these same markers.
    provider = "extern c threadsafe proc inc = increase in with:word else?:word ok with else err with"
    path.write_text(probe.format(worker=provider, statement="parallel inc %Inputs | keep -> done bad bad bad bad"))
    run(VIVE, "check", path)

    # The backing buffer stays private to a worker that received only a child.
    child = """proc whole in backing:buffer<word> spare:word ok = err =
  locals value:word
  set value 99
  buffer.exchange backing 1 value ?
  return ok
end
proc visit in child:mutslice<word> index:word ok = err =
  {statement}
done: return ok
end
"""
    for statement in ("call whole ?", "taildispatch index in whole -> done"):
        path.write_text(child.format(statement=statement))
        reject(path, "'whole' expects 2 arguments")

    # A grant-only cut supplies zero slots, even when the caller has a live tag.
    grant = """import std.transaction
proc work in x:word @txn:fresh ok x:word @txn:fresh err x:word @txn:fresh
  return ok
end
proc keep in v:word ok v err v
  return ok
end
proc ask in tag:word @txn:fresh ok tag:word @txn:fresh err tag:word @txn:fresh
  {statement}
done: return ok
bad: return err
end
"""
    for statement in ("dispatch tag in work with @txn:left -> done bad",
                      "parallel work @txn:left | keep tag -> done bad bad bad bad",
                      "fork work keep @txn:left -> done bad"):
        path.write_text(grant.format(statement=statement))
        reject(path, "'work' expects 1 arguments")


def worker_grants(path):
    source = """import std.channel
import std.transaction
proc send in @tx @txn:fresh ok @tx @txn:fresh err @tx @txn:fresh
  return ok
end
proc receive in @rx ok @rx err @rx
  return ok
end
pub proc probe in @tx @rx @txn:fresh ok @tx @rx @txn:fresh err @tx @rx @txn:fresh !{{spawn}}
  parallel {arms} -> done bad bad bad bad
done: return ok
bad: return err
end
"""
    # Naming one arm's endpoint leaves other grants inferred from the signatures.
    path.write_text(source.format(arms="send | receive @rx"))
    run(VIVE, "check", path)
    for arms, error in (("send @rx | receive", "parallel grant '@rx' disagrees"),
                        ("send | receive @txn:right", "parallel grant '@txn:right' disagrees"),
                        ("send @tx | receive @tx", "endpoint is named twice")):
        path.write_text(source.format(arms=arms))
        reject(path, error)


def admission(work):
    interface = json.loads(run(TOOLS / "declarations", ROOT))
    assert {entry["name"] for entry in interface["procedures"]} == {"main", "bump", "increment", "run_twice", "twice"}

    worker_cuts(work / "cuts.vive")
    worker_grants(work / "grants.vive")
    main = work / "main.vive"
    words = work / "words.vive"
    main.write_text(ROOT.read_text())
    leaves = (FIXTURES / "words.vive").read_text()
    byte_leaf = (
        "pub proc increment in input:bytes out?:word ok = out err =\n"
        "  bytes.len out input\n  return ok\nend\n"
    )
    for source, reason in [
        (leaves.replace("pub proc increment", "proc increment"), "increment"),
        (leaves.replace(leaves[:leaves.index("pub proc twice")], byte_leaf), "bytes"),
    ]:
        words.write_text(source)
        run(VIVE, "check", words)
        reject(main, reason)

    # An import in a sibling file cannot change an unannotated frame's vocabulary.
    words.write_text(leaves)
    (work / "choice.vive").write_text(
        "proc choice in - ok = err =\n  branch yes no\nyes:\n  return ok\nno:\n  return err\nend\n"
    )
    main.write_text('import "choice.vive"\n' + ROOT.read_text())
    run(VIVE, "check", main)
    main.write_text(ROOT.read_text() + (work / "choice.vive").read_text())
    run(VIVE, "check", main)
    main.write_text('import "choice.vive"\n' + ROOT.read_text())
    (work / "choice.vive").write_text("import nonexistent\n")
    reject(main, "nonexistent")
    print("Linked signatures, argument and grant partitions, and sibling imports passed")


if __name__ == "__main__":
    replay(admission)
