"""Tiny pure same_bytes regression; no receipts, readers or child processes."""
import ast
from pathlib import Path
import sys
sys.dont_write_bytecode=True

def deny(event,args):
    if event in ('subprocess.Popen','os.system','os.posix_spawn','os.fork','os.exec','socket.connect'):
        raise RuntimeError('process/network forbidden in byte control')
sys.addaudithook(deny)
source=Path(__file__).resolve().with_name('check_saved.py')
tree=ast.parse(source.read_bytes());nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in ('need','same_bytes')]
if {n.name for n in nodes}!={'need','same_bytes'}:raise ValueError('missing actual helper')
namespace={};exec(compile(ast.Module(body=nodes,type_ignores=[]),str(source),'exec',dont_inherit=True),namespace)
compare=namespace['same_bytes']
for left,right in ((b'',b''),(b'a',b'a'),(b'\x00\xff\n',b'\x00\xff\n')):compare(left,right)
for left,right in ((b'a',b'b'),(b'a',b'aa'),(b'a','a'),('a',b'a'),(b'a',bytearray(b'a')),(bytearray(b'a'),b'a'),(True,b'1')):
    try:compare(left,right)
    except ValueError:pass
    else:raise ValueError('accepted unequal or nonexact bytes')
if any(n=='surface' or n.startswith('surface.') for n in sys.modules):raise ValueError('language import')
print('PASS: 3 exact-byte positives,7 unequal/type-confusion refusals;0receipts/readers/childprocesses')
