"""Check fields, generic signatures and generated frame statements."""
import subprocess

from caller import BIN, run, run_cases


def declared_properties(work):
    path = work / 'fields.vive'
    path.write_text("""places: word
record Pair len capacity paired spare:word
record Box left:Pair
fn obtain(take x:word) -> out:word
  out = move x
fn extend(edit b:Box)
  b.left.len = b.left.len +% b.left.capacity
fn project(take b:Box) -> out:word
  extend(edit b)
  spare = obtain(move b.left.spare)
  return b.left.len
fn entry val n -> out
  b = Box(Pair(n,2,3,9))
  return project(move b)
""")
    run_cases(path, entry=[(13, 15), (2**64 - 1, 1)])

    provider = work / 'triples.vive'
    provider.write_text("""module triples;
pub struct Point<T> align 8 { x y:T; z:u32; }
signature: self:&Self;
signature Read(self) -> value:word;
pub interface Coordinates { fn sum_xy: Read; }
impl Coordinates for Point<word> { sum_xy = add_xy; }
fn add_xy(p:&Point<word>) -> value:word = p.x +% p.y;
""")
    path.write_text("""import triples.vive
fn total(n:word) -> sum:word
  let row:Point<word> = Point(n, 2, 1)
  return Coordinates.sum_xy(&row)? +% word(row.z)
""")
    run_cases(path, total=[(13, 16), (2**64 - 1, 2)])

    provider.write_text("""frame module triples;
private mobile record Point<T> derive copy forget { read x read y:T; z:word; }
fn pack(n:word) -> out:Point<word> { return Point(n, 2, 0, 1); }
""")
    client = """import triples.vive
fn read_pair(n:word) -> out:word
  row = pack(n)?
  let rows:Point<word>[1]
  array.fill rows row
  return row.x +% rows[0].x +% row.read +% row.y
"""
    path.write_text(client)
    run_cases(path, read_pair=[(13, 28)])
    for source in (client.replace('row.y', 'row.z'),
                   client.replace('rows[0].x', 'rows[0].z'),
                   client.replace('  return row.x', '  rows[0].x = 3\n  return row.x')):
        path.write_text(source)
        hidden = subprocess.run([BIN / 'vive', 'check', path], capture_output=True, text=True)
        assert hidden.returncode, source
        if 'row.z' in source:
            assert 'private' in hidden.stderr + hidden.stdout

    provider.write_text("""private mobile record Point<T> read x read y:T z:word derive copy forget
fn pack(n:word) -> out:Point<word> = Point(n, 2, 0, 1)
""")
    path.write_text(client.replace('read_pair', 'read_index'))
    run_cases(path, read_index=[(13, 28)])


def input_defaults(work):
    source = work / 'stride.vive'
    source.write_text("""signature Input x:word step:word=7
private fn span ..Input stride:word=2 -> key:word, at width:word = 0, x +% stride, step
fn measure x:word -> word
  code start size = span(x)?
  return code +% start +% size
""")
    run_cases(source, measure=[(0, 9), (2**64 - 1, 8)])


def named_families(work):
    source = work / 'families.vive'
    source.write_text("""signature Value x:T -> T
private fn echo<T>: Value = x
signature Relay<T> x:T -> T
private fn forward cold: Relay = echo(x)?
fn probe n:word -> word = forward(n)?
""")
    run_cases(source, probe=[(1, 1), (2**64 - 1, 2**64 - 1)])


def embedded_markers(work):
    source = work / 'markers.vive'
    source.write_text("/*\npub fn hidden()\n  return\n*/\n")
    rejected = subprocess.run([BIN/'vive', 'check', source], text=True, capture_output=True)
    assert rejected.returncode == 1 and "markers.vive:1: expected" in rejected.stderr.splitlines()[0], rejected.stderr
    source.write_text("""// Expose the first real declaration after both kinds of slash note.
/*
import missing.vive
fn hidden
*/
proc value in val end:word result?:word ok = result err =
  surface\t{
    /* The next line belongs to this comment.
end
    */
    return
end
    ;
  } # done
end # next procedure

proc physical in val end:word result?:word ok = result err =
  surface\tframe {
    return ok(result =
end
    );
  }
end

fragment Complete()
  return ok(result = end);

proc generated in val end:word result?:word ok = result err =
  surface\tframe {
    /* These rows are hidden from import, family and header discovery.
import missing.vive
  expand Missing()
family Broken
fragment Bad
instantiate Nothing
codes Fake lookup missing
static for name in nowhere
fn broken
proc broken
signature bad
    */
    expand Complete()
  }
end

private fn adjust(edit x)
/* The closing row also contains a live update.
private fn adjust(garbage)
import missing.vive
  */ x +%= 3

proc inferred in val x:word value?:word ok = value err =
  set value x
  call adjust value -> good bad
good:
  return ok
bad:
  return err
end
""")
    identity = [(7, 7), (2**64 - 1, 2**64 - 1)]
    run_cases(source, value=identity, physical=identity, generated=identity,
              inferred=[(4, 7), (2**64 - 1, 2)])


def generated_exchange(work):
    source = work / 'exchange.vive'
    source.write_text("""private record Group stamp:word derive forget
private proc mark in groups:buffer<Group> val x:word ok = err =
  surface frame {
    groups[0].stamp = x;
    return ok;
  }
end

fn stamped(x:word) -> result:word
  let groups:buffer<Group>
  buffer.init groups 1 ?
  on fail drop(groups)
  row = Group(0)
  buffer.put groups row ?
  invoke mark groups x ?
  result = groups[0].stamp
  drop groups
""")
    run_cases(source, stamped=[(7, 7), (2**64 - 1, 2**64 - 1)])


if __name__ == '__main__':
    run(declared_properties, input_defaults, named_families, embedded_markers, generated_exchange)
