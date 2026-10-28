"""Check custody for live loans, mandatory payloads and opaque drain handles."""
from pathlib import Path
import os,subprocess as sp,tempfile
from subject import BIN,CORE

def run(tmp):
    for family in ('map','set'):
        collection='HashMap' if family=='map' else 'HashSet'
        file=tmp/'client.vive';module=os.path.relpath(CORE/'std'/('owned_hash_'+family+'.vive'),tmp)
        shared=f'import {module}\nresource Duty value:owner\n'
        ty='<word,word>' if family=='map' else '<word>'
        mandatory='<word,Duty>' if family=='map' else '<Duty>'
        q=collection+ty;d=collection+'Drain'+ty
        dq=collection+mandatory;dd=collection+'Drain'+mandatory
        clients=[
            ('exhaust',f'proc allowed in c:{dd} q?:{dq} ok q err c\n  call {family}_drain_finish_empty{mandatory} c q ?\n  return ok',None),
            ('close',f'proc forbidden in c:{dd} q?:{dq} ok q err c\n  call {family}_drain_close{mandatory} c q ?\n  return ok','no implicit disposer'),
            ('drop',f'proc forbidden in c:{d} ok - err -\n  drop c\n  return ok','no implicit disposer'),
            ('source loan',f'proc forbidden in q:{q} c?:{d} ok c err q\n  locals r:ref<{q}>\n  ref.local r q\n  call {family}_drain{ty} q c -> done refused\ndone:\n  drop r\n  return ok\nrefused:\n  drop r\n  return err','live read span or reference'),
            ('source reuse',f'proc forbidden in q:{q} c?:{d} ok c err q\n  locals n:word\n  call {family}_drain{ty} q c ?\n  call {family}_len{ty} q n -> done done\ndone:\n  return ok','not definitely live')]
        for name,body,why in clients:
            file.write_text(shared+body+'\nend\n')
            res=sp.run([BIN/'vive','check',file],capture_output=True,text=True)
            if why:assert res.returncode==1 and why in res.stderr,(family,name,res.stderr)
            else:assert res.returncode==0,(family,name,res.stderr)
        print(family,'mandatory exhaustion accepted; early close, implicit drop, loan and moved-source misuse refused')

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as directory:run(Path(directory))
