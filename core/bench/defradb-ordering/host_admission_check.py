"""Exercise typed host admission and borrow escape rejection."""
from pathlib import Path
import re
import subprocess
import tempfile
HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]

def main():
    source=(HERE.parents[2]/'ports/defradb/index_order_prefix/ordering.vive').read_text()
    cases=[
        ('receiver type',source.replace('field conditions order Order.conditions','field conditions index Order.conditions'),'expected Order, found Index'),
        ('string operands',source.replace('str-eq name indexed','str-eq n indexed'),'expected str, found word'),
        ('slice operands',source.replace('get condition conditions i else invalid_order','get condition order i else invalid_order'),'is not a host slice'),
        ('bounds edge',source.replace('get condition conditions i else invalid_order','get condition conditions i'),'a fallible operation requires a failure edge'),
        ('large index',source.replace('get condition conditions i else invalid_order','get condition conditions 18446744073709551616 else invalid_order'),'is out of range'),
        ('host write',source.replace('len n conditions','store conditions 0 0'),'expected owner, found slice.Condition'),
        ('unknown host type',source.replace('fields:slice.str desc:bool','fields:slice.str desc:bool unknown:Undeclared'),'unknown record'),
        ('repeated success result',source.replace('ok result:word err result:word','ok result:word result:str err result:word'),'duplicate exit slot'),
        ('repeated failure result',source.replace('ok result:word err result:word','ok result:word err result:word result:word'),'duplicate exit slot'),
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
            result=subprocess.run([str(CORE/'tools/rust_host.py'),'export',str(path),proc],cwd=CORE,capture_output=True,text=True)
            assert result.returncode!=0, label
            assert diagnostic in result.stdout+result.stderr,(label,result.stdout,result.stderr)
            if label == 'large index':
                line = next(i for i, text in enumerate(body.splitlines(), 1) if '18446744073709551616' in text)
                assert f'{path.name}:{line}:' in result.stderr, (label, result.stderr)
        records=[('type',['field']),('Host-Record',['some-field']),('A',['value','b_value']),
                 ('a',['value']),('A_b',['value']),('_',['self']),
                 ('ViveEsc_116_121_112_101',['field']),('Self',['type'])]
        body=[f"host {name} "+' '.join(f'{field}:word' for field in fields)+
              ' # borrowed host fields' for name,fields in records]
        body+=['proc names in '+' '.join(f'val x{i}:{name}' for i,(name,_) in enumerate(records))+
               ' result?:word ok result:word err result:word','  locals temp:word','  set result 0']
        expected=0
        for i,(name,fields) in enumerate(records):
            for field in fields:
                expected=10*expected+sum(len(fs) for _,fs in records[:i])+fields.index(field)+1
                body += [f'  field temp x{i} {name}.{field}','  mul result result 10','  add result result temp']
        body+=['  return ok','end']
        path.write_text('\n'.join(body)+'\n')
        with path.open('a') as mixed:
            mixed.write("\nproc successor in val x:word out?:word ok = out err =\n  add out x 1\n  return ok\nend\n")
        scalar = subprocess.check_output([str(CORE/'tools/rust_host.py'), 'export', str(path), 'successor'], text=True)
        rust = Path(tmp)/'ordinary.rs'
        rust.write_text(scalar + "\nfn main() { assert_eq!(evaluate(41), Some(42)); }\n")
        subprocess.run([CORE / "tools/rust_host.py", "rustc", '--edition=2021','-Awarnings',str(rust),'-o',str(rust.with_suffix(''))],check=True)
        subprocess.run([str(rust.with_suffix(''))],check=True)
        generated = subprocess.check_output([str(CORE/'tools/rust_host.py'),'export',str(path),'names'],cwd=CORE,text=True)
        types=re.findall(r'^type (\w+);$',generated,re.M)
        methods=re.findall(r'^fn (\w+)<\x27call>\(x: &\x27call Self::(\w+)\) -> u64;$',generated,re.M)
        implementation=['struct Binding;','impl Host for Binding {']
        implementation += [f'type {name} = ();' for name in types]
        implementation += [f"fn {method}<'call>(_: &'call Self::{name}) -> u64 {{ {i+1} }}" for i,(method,name) in enumerate(methods)]
        implementation += ['}',f"fn main() {{ assert_eq!(evaluate::<Binding>({', '.join('&()' for _ in records)}), (true,{expected})); }}"]
        rust=Path(tmp)/'names.rs';binary=Path(tmp)/'names'
        rust.write_text(generated+'\n'+'\n'.join(implementation))
        subprocess.run([CORE / "tools/rust_host.py", "rustc", '--edition=2021','-Awarnings',str(rust),'-o',str(binary)],check=True)
        subprocess.run([str(binary)],check=True)
    print(f'{len(cases)} typed host admission rejections passed')
    print('Commented host declarations and Rust keyword, punctuation and colliding host names executed correctly')
if __name__=='__main__': main()
