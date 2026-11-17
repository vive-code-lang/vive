"""Independent Source import recipe; materialization does not invoke the compiler."""
from pathlib import Path

LIBRARY='''module numeric_library;
pub domain Offset = 0..2;
domain T = 0..255;
pub maximum[T](a:T,b:T)->T { if a>b { return a; } return b; }
pub choose[T](flag:Bool,a:T,b:T)->T { if flag { return a; } return b; }
pub adjust[T](value:T,extra:Offset)->T { return value+T(extra); }
pub deferred[T](n:T)->T { return 1; }
'''
CONTROL_LIBRARY='''module numeric_library;
pub domain Offset = 0..2;
'''
A_HEAD='''module client_a;
import numeric_library as lib;
import numeric_library as again;
pub domain Count = 0..2;
pub domain Byte = 0..255;
'''
A_PUBLIC='''pub run_count(a:Count,b:Count)->Count { return lib.maximum(a,b); }
pub run_repeat(a:Count,b:Count)->Count { first:Count := lib.maximum(a,b); return again.maximum(first,b); }
pub run_byte(a:Byte,b:Byte)->Byte { return lib.maximum(a,b); }
pub run_choose(flag:Bool)->Count { return lib.choose(flag,Count(1),Count(2)); }
pub run_adjust(value:Byte,extra:lib.Offset)->Byte { return lib.adjust(value,extra); }
'''
A_CONTROL='''maximum_count(a:Count,b:Count)->Count { if a>b { return a; } return b; }
maximum_byte(a:Byte,b:Byte)->Byte { if a>b { return a; } return b; }
choose_count(flag:Bool,a:Count,b:Count)->Count { if flag { return a; } return b; }
adjust_byte(value:Byte,extra:lib.Offset)->Byte { return value+Byte(extra); }
'''
B_HEAD='''module client_b;
import numeric_library as lib;
pub domain Twin = 0..2;
pub domain Byte = 0..255;
domain Hidden = 0..2;
'''
B_PUBLIC='''pub run_twin(a:Twin,b:Twin)->Twin { return lib.maximum(a,b); }
pub run_hidden(a:Byte,b:Byte)->Byte { x:Hidden := Hidden(a); y:Hidden := Hidden(b); return Byte(lib.maximum(x,y)); }
'''
B_CONTROL='''maximum_twin(a:Twin,b:Twin)->Twin { if a>b { return a; } return b; }
maximum_hidden(a:Hidden,b:Hidden)->Hidden { if a>b { return a; } return b; }
'''
MAIN='''module main;
import client_a as a;
import client_b as b;
pub run(x:a.Count,y:a.Count)->a.Count { return a.run_count(x,y); }
'''


def materialize(directory,*,treatment='candidate',root='main'):
    directory=Path(directory);directory.mkdir(parents=True,exist_ok=True)
    if treatment=='candidate':library,a,b=LIBRARY,A_HEAD+A_PUBLIC,B_HEAD+B_PUBLIC
    elif treatment=='concrete-control':
        library=CONTROL_LIBRARY
        a=A_HEAD+A_CONTROL+A_PUBLIC.replace('lib.maximum(a,b)','maximum_count(a,b)',2).replace('again.maximum(first,b)','maximum_count(first,b)').replace('lib.maximum(a,b)','maximum_byte(a,b)').replace('lib.choose(','choose_count(').replace('lib.adjust(','adjust_byte(')
        b=B_HEAD+B_CONTROL+B_PUBLIC.replace('lib.maximum(a,b)','maximum_twin(a,b)').replace('lib.maximum(x,y)','maximum_hidden(x,y)')
    else:raise ValueError('unknown treatment')
    for name,data in [('numeric_library',library),('client_a',a),('client_b',b),('main',MAIN)]:
        (directory/(name+'.vive')).write_text(data)
    return directory/(root+'.vive')


# Full standalone sources isolate unused-public preflight. These are prospective
# semantic outcomes, not observations of the old private-only compiler.
NEGATIVES={
'unknown-variable':('S_NAME','module bad; pub bad[T](n:T)->T { return typo; }'),
'unknown-assignment':('S_NAME','module bad; pub bad[T](n:T)->T { missing=n; return n; }'),
'unknown-call':('S_NAME','module bad; pub bad[T](n:T)->T { return missing(n); }'),
'unknown-annotation':('S_TYPE','module bad; pub bad[T](n:T)->T { copy:Missing := n; return n; }'),
'duplicate-binding':('S_DUPLICATE','module bad; pub bad[T](n:T)->T { copy:T := n; copy:T := n; return copy; }'),
'branch-scope-escape':('S_NAME','module bad; pub bad[T](n:T)->T { if true { copy:T := n; } return copy; }'),
'loop-scope-escape':('S_NAME','module bad; pub domain N=0..2; pub bad[T](n:T)->T { for i in 0..N(1) { copy:T := n; } return copy; }'),
'private-auxiliary':('S_VISIBILITY','module bad; domain Secret=0..2; pub bad[T](n:T,k:Secret)->T { return n; }'),
'nonscalar-auxiliary':('S_UNSUPPORTED','module bad; pub domain N=0..2; pub bad[T](n:T,k:Result[N,N])->T { return n; }'),
'declared-effect-reachability':('S_UNSUPPORTED','module bad; pub domain N=0..2; helper(x:N)->N !{spawn} { return x; } pub bad[T](n:T)->T { ignored:N := helper(N(0)); return n; }'),
'unused-private-unchanged':('S_INFERENCE','module bad; pub domain N=0..2; unused[T](n:T)->T { return n; } pub run(n:N)->N { return n; }'),
}
PREFLIGHT_POSITIVES={
'nested-local-scope':'''module valid; pub domain N=0..2;
pub deferred[T](n:T)->T { copy:T := n; if true { copy:T := n; copy=n; } for i in 0..N(1) { copy:T := n; copy=n; } return copy; }
''',
'closed-pure-callee':'''module valid; pub domain N=0..2;
helper(x:N)->N { return x; }
pub deferred[T](n:T)->T { ignored:N := helper(N(0)); return n; }
''',
}
PROVIDER_SOURCE='''module provider_closure;
pub domain N=0..2;
native(x:N)->N = raw_identity;
pub deferred[T](n:T)->T { ignored:N := native(N(0)); return n; }
'''
PROVIDER_CORE='''proc raw_identity in x:word result?:word ok result err -
start:
  set result x
  return ok
'''


def materialize_refusal(directory,case):
    directory=Path(directory);directory.mkdir(parents=True,exist_ok=True)
    code,source=NEGATIVES[case];path=directory/'bad.vive';path.write_text(source+'\n');return path,code
