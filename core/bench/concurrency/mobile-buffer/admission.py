"""Check mobility at the actual transport and through generic calls and worker-local construction."""
import argparse
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def main():
    p = argparse.ArgumentParser()
    p.add_argument('work', type=Path)
    p.add_argument('--vive', type=Path, default=CORE / '.lake/build/bin/vive')
    args = p.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    rows = []

    def check(name, body, failure=None):
        file = args.work / (name + '.vive')
        file.write_text(body)
        with subprocess.Popen([args.vive, 'check', file], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as proc:
            out, err = proc.communicate(timeout=30)
            rows.append([name, proc.pid, proc.returncode, out.strip(), err.strip()])
        (args.work / 'checks.json').write_text(json.dumps(rows, indent=2) + '\n')
        if proc.returncode != (1 if failure else 0) or (failure and failure not in err):
            raise RuntimeError((name, out, err))

    types = 'mobile resource Mobile id:word\nresource Affine id:word\nrecord Box<T> item:T\nopaque Cursor\n'
    types += 'pub sealed mobile variant Reply<T> = Empty | Ready value:T\n'
    transport = ('private foreign trusted transfer nounwind proc send_raw<T> c test_transfer in d:buffer<T> ok - err d\n'
                 'private proc relay<T> in d:buffer<T> ok - err d\n  call send_raw<T> d ?\n  return ok\nend\n'
                 'private proc forward<T> in d:buffer<T> ok - err d\n  call relay<T> d ?\n  return ok\nend\n')
    def forwarded(t):
        return types + transport + (f'proc root in d:buffer<{t}> ok - err d\n  call forward<{t}> d ?\n  return ok\nend\n')
    check('nested-mobile', forwarded('Box<Mobile>'))
    check('nested-affine', forwarded('Box<Affine>'), "call 'forward': 'Box<Affine>' is not mobile")
    check('mobile-reply', forwarded('Reply<Mobile>'))
    check('affine-payload', forwarded('Reply<Affine>'), "is not mobile")
    check('opaque-transit', forwarded('Cursor'), 'is not mobile')
    check('word-specialization', forwarded('word'))
    check('same-ABI-two-types', forwarded('Box<Mobile>') +
          'proc words in d:buffer<word> ok - err d\n  call forward<word> d ?\n  return ok\nend\n')
    phantom = ('private proc project<T,Tag> in d:buffer<T> ok - err d\n  call relay<T> d ?\n  return ok\nend\n'
               'proc keep_phantom in d:buffer<Mobile> ok - err d\n  call project<Mobile,Affine> d ?\n  return ok\nend\n')
    check('unused-affine-phantom', types + transport + phantom)
    cycle = ('private proc one<T> in n:word b:buffer<T> ok n err =\n  eq n 0 else other\n  call relay<T> b ?\n  return ok\n'
             'other:\n  sub n n 1\n  call two<T> n b ?\n  return ok\nend\n'
             'private proc two<T> in n:word b:buffer<T> ok n err =\n  call one<T> n b ?\n  return ok\nend\n'
             'proc use_cycle in n:word b:buffer<ELT> ok n err =\n  call two<ELT> n b ?\n  return ok\nend\n')
    check('recursive-mobile', types + transport + cycle.replace('ELT', 'Mobile'))
    check('recursive-affine', types + transport + cycle.replace('ELT', 'Affine'), "call 'two': 'Affine' is not mobile")
    local = ('private proc noop in - ok - err -\n  return ok\nend\n'
             'private proc worker in n:word ok = err =\n  locals b:buffer<ELT>\n  buffer.init b 0 ?\n'
             '  call forward<ELT> b else recovered\n  return ok\nrecovered:\n'
             '  buffer.release_empty b else recovered\n  return err\nend\n'
             'proc start in n:word ok = err =\n  parallel worker n | noop -> yes no no no no\nyes:\n  return ok\nno:\n  return err\nend\n')
    check('mobile-worker-local', types + transport + local.replace('ELT', 'Box<Mobile>'))
    check('affine-worker-local', types + transport + local.replace('ELT', 'Box<Affine>'), "call 'forward': 'Box<Affine>' is not mobile")
    local_use = ('private proc noop in - ok - err -\n  return ok\nend\nprivate proc worker in n:word ok = err =\n'
                 '  locals f:Affine k:word\n  set k n\n  pack f k\n  unpack f k\n  return ok\nend\n'
                 'proc start in n:word ok = err =\n  parallel worker n | noop -> done done done done done\ndone:\n  return ok\nend\n')
    check('local-affine-use', types + transport + local_use)
    spawn = ('private proc view in data:bytes ok = err =\n  return ok\nend\n'
             'private proc hold<T> in x:T ok = err =\n  return ok\nend\n'
             'private proc launch<T> in x:T data:bytes ok = err =\n  parallel hold<T> x | view data -> done done done done done\ndone:\n  return ok\nend\n'
             'proc root in x:ELT data:bytes ok = err =\n  call launch<ELT> x data ?\n  return ok\nend\n')
    check('generic-mobile-capture', types + spawn.replace('ELT', 'Box<Mobile>'))
    check('generic-affine-capture', types + spawn.replace('ELT', 'Box<Affine>'), "call 'launch': 'Box<Affine>' is not mobile")
    joined_views = """private proc occupied<T> in data:slice<T> ok = err =
  locals item:ref<T>
  slice.get item data 0 ?
  drop item
  return ok
end
private proc joined<T> in left:slice<T> right:slice<T> ok = err =
  parallel occupied<T> left | occupied<T> right -> done done done done done
done: return ok
end
private proc relay<U,Unused> in left:slice<U> right:slice<U> ok = err =
  call joined<U> left right ?
  return ok
end
proc read_pair in left:slice<ELT> right:slice<ELT> ok = err =
  call relay<ELT,owner> left right ?
  return ok
end
"""
    check('forwarded-scalar-views', joined_views.replace('ELT', 'word'))
    read_tags = joined_views.replace('ELT', 'Row<Tag>')
    wrapped = "record Row<T> payload:T\n"
    check('sealed-readers', "resource Tag id:word derive share\n" + wrapped + read_tags)
    check('mobile-does-not-grant-sharing', "mobile resource Tag id:word\n" + wrapped + read_tags,
          "cannot be shared across workers")
    check('untyped-owner', joined_views.replace('ELT', 'owner'),
          "call 'relay': 'owner' cannot be shared across workers")
    check('nongeneric-transfer', types + 'private foreign trusted transfer nounwind proc get c give in d?:buffer<Mobile> ok d err -\n')
    check('nongeneric-affine-transfer', types + 'private foreign trusted transfer nounwind proc get c give in d?:buffer<Affine> ok d err -\n', 'is not mobile')
    check('unmarked-generic-foreign', types + transport.replace('trusted transfer', 'trusted threadsafe'), 'non-generic declarations')
    check('mixed-element-provider', types + 'private foreign trusted transfer nounwind proc bad<T,U> c mixed in a:buffer<T> b?:buffer<U> ok b err a\n', 'one common element type')
    check('bare-foreign-element', types + 'private foreign trusted transfer nounwind proc bad<T> c bare in a:T b?:buffer<T> ok b err a\n', 'one common element type')
    check('false-custody', types + 'private foreign trusted transfer nounwind proc bad<T> c kept in a:buffer<T> ok a err a\n', 'transfer on success')
    lib = os.path.relpath(CORE / 'std/owned_channel.vive', args.work)
    check('instance-type', f'import {lib}\n' + types + 'proc wrong in tx:BufferSender<Mobile> b:buffer<word> w:word ok tx w err =\n  call buffer_send<word> tx b w ?\n  return ok\nend\n', 'expected')
    check('mandatory-element-drop', types + 'proc bad in b:buffer<Mobile> ok - err -\n  drop b\n  return ok\nend\n', 'no implicit disposer')
    cursor = 'import ' + os.path.relpath(HERE / 'cursor.vive', args.work) + '\n'
    check('cursor-read-and-close', cursor + (
        'proc good in c:DbCursor value?:word ok value err -\n'
        '  call next_cursor c value else eof\nclose:\n  call close_cursor c else close\n'
        '  return ok\neof:\n  call close_cursor c else eof\n  return err\nend\n'))
    check('cursor-read-after-close', cursor + (
        'proc stale in c:DbCursor value?:word ok value err -\n'
        'close:\n  call close_cursor c else close\n  call next_cursor c value ?\n  return ok\nend\n'),
        "'c' is not definitely live")
    check('cursor-handle-forgery', cursor + (
        'proc forge in word:word c?:DbCursor ok c err word\n  pack c word\n  return ok\nend\n'),
        "'DbCursor' is private to its module")
    print(sum(not row[2] for row in rows), 'admitted,', sum(row[2] for row in rows), 'rejected at intended sites')


if __name__ == '__main__':
    main()
