"""Exercise typed host admission and borrow escape rejection."""
from pathlib import Path
import subprocess
import tempfile
HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]

def main():
    source=(HERE/'host.vive').read_text()
    cases=[
        ('receiver type',source.replace('field conditions order Order.conditions','field conditions index Order.conditions'),'primitive requires'),
        ('string operands',source.replace('str-eq name indexed','str-eq n indexed'),'primitive requires'),
        ('slice operands',source.replace('get condition conditions i else invalid_order','get condition order i else invalid_order'),'primitive requires'),
        ('bounds edge',source.replace('get condition conditions i else invalid_order','get condition conditions i'),'input type'),
        ('large index',source.replace('get condition conditions i else invalid_order','get condition conditions 18446744073709551616 else invalid_order'),'exceeds a word'),
        ('host write',source.replace('len n conditions','store conditions 0 0'),'primitive requires'),
        ('unknown host type',source.replace('fields:slice.str desc:bool','fields:slice.str desc:bool unknown:Undeclared'),'host types must refer'),
        ('borrow escape','''host Box name:str
proc escaped in box:Box text ok text:str err text:str
  field text box Box.name
  return ok
end
''','cannot escape'),
    ]
    with tempfile.TemporaryDirectory(prefix='vive-host-admission-') as tmp:
        path=Path(tmp)/'case.vive'
        for label,body,diagnostic in cases:
            path.write_text(body)
            proc='escaped' if label=='borrow escape' else 'ordering_host'
            result=subprocess.run(['lake','env','lean','--run',str(HERE/'HostLeaf.lean'),str(path),proc],cwd=CORE,capture_output=True,text=True)
            assert result.returncode!=0, label
            assert diagnostic in result.stdout+result.stderr,(label,result.stdout,result.stderr)
    print(f'{len(cases)} typed host admission rejections passed')
if __name__=='__main__': main()
