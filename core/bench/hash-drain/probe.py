"""Check custody for live loans, mandatory payloads and opaque drain handles."""
from pathlib import Path
import subprocess as sp,tempfile
from subject import BIN

def run(tmp):
    for family in ('map','set'):
        collection='table.' + family.title()
        file=tmp/'client.vive'
        shared=f'import std.{family} as table\nresource Duty value:owner\n'
        ty='<word,word>' if family=='map' else '<word>'
        mandatory='<word,Duty>' if family=='map' else '<Duty>'
        q=collection+ty;d='table.Drain'+ty
        dq=collection+mandatory;dd='table.Drain'+mandatory
        clients=[
            ('exhaust',f'pub proc allowed in c:{dd} q?:{dq} ok q err c\n  call table.drain_finish_empty{mandatory} c q ?\n  return ok',None),
            ('close',f'pub proc forbidden in c:{dd} q?:{dq} ok q err c\n  call table.drain_close{mandatory} c q ?\n  return ok','no implicit disposer'),
            ('discard',f'pub proc forbidden in c:{dd} ok - err -\n  call table.drain_discard{mandatory} c ?\n  return ok','no implicit disposer'),
            ('drop',f'pub proc forbidden in c:{d} ok - err -\n  drop c\n  return ok','no implicit disposer'),
            ('source loan',f'pub proc forbidden in q:{q} c?:{d} ok c err q\n  locals r:ref<{q}>\n  ref.local r q\n  call table.drain{ty} q c -> done refused\ndone:\n  drop r\n  return ok\nrefused:\n  drop r\n  return err','live read span or reference'),
            ('source reuse',f'pub proc forbidden in q:{q} c?:{d} ok c err q\n  locals n:word\n  call table.drain{ty} q c ?\n  call table.len{ty} q n -> done done\ndone:\n  return ok','not definitely live')]
        for name,body,why in clients:
            file.write_text(shared+body+'\nend\n')
            res=sp.run([BIN/'vive','check',file],capture_output=True,text=True)
            if why:assert res.returncode==1 and why in res.stderr,(family,name,res.stderr)
            else:assert res.returncode==0,(family,name,res.stderr)
        print(family,'accepts mandatory exhaustion and refuses early close, discard, implicit drop, live loans and source reuse')

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as directory:run(Path(directory))
