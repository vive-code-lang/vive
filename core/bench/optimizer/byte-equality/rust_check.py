"""Compare safe borrowed Rust exports with the independent checked-machine frames."""
from pathlib import Path
import ctypes
import os
import subprocess
import tempfile
HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
MAX = 2**64-1

def cases():
    for n in (*range(18), 31, 32, 33, 127):
        a = bytes(range(n))
        positions = range(n) if n <= 17 else (0,n//2,n-1)
        changed = (a[:i]+bytes([a[i]^0x80])+a[i+1:] for i in positions)
        for b in (a, a[:-1], a+b'X', *changed):
            yield 'text_equal', a, b, 0, 0, int(a==b)
    for a,b,i,end,value in ((b'abc',b'abc',0,3,7),(b'abc',b'abc',1,2,7),
            (b'ab',b'abx',0,3,11),(b'abc',b'ab',0,3,2),(b'abc',b'axc',0,3,4),
            (b'abc',b'xbc',0,3,4),(b'',b'',0,0,7),(b'abc',b'abc',2,1,3),
            (b'ab',b'ab',MAX,2,MAX)):
        yield 'prefix_exit',a,b,i,end,value
    for a,b,i,end,value in ((b'',b'',0,0,173),(b'ax',b'ax',0,2,120),
            (b'ax',b'ay',0,2,300),(b'ax',b'a',0,2,301),(b'ab',b'xb',1,2,98)):
        yield 'observed',a,b,i,end,value
    a,b=bytes.fromhex('80010203040506'),bytes.fromhex('ffdecafed00199')
    for i,n in ((0,0),(1,0),(0,1),(2,1),(1,2),(MAX,0),(0,MAX)):
        value=(int.from_bytes(a[i:i+6],'little') ^ int.from_bytes(b[n:n+6],'big')
               if i+6<=len(a) and n+6<=len(b) else 'err')
        yield 'read_six',a,b,i,n,value
    for n in (*range(17), 25, 49):
        data = bytes(range(1, n+1))
        for start, stop in ((0,n),(1,n),(0,n+1),(7,4),(MAX-1,MAX)):
            fits = all(i+5 <= n for i in range(start, stop, 7))
            yield 'records_fit',data,b'',start,stop,int(fits)
            pos, field, result, saved = start, 177, 1, 91
            while pos < stop:
                if pos+2 > n:
                    result = field
                    break
                field = int.from_bytes(data[pos:pos+2], 'big')
                saved = field ^ start
                pos += 2
                if pos+4 > n:
                    result = field
                    break
                field = int.from_bytes(data[pos:pos+4], 'little')
                pos += 4
            yield 'last_field',data,b'',start,stop,result
            yield 'last_record',data,b'',start,stop,field
            yield 'retained_read',data,b'',start,stop,(saved + field) & MAX
            swap_ok = (stop + 1) // 2 * 2 <= n
            yield 'record_swap',data,b'',start,stop,((start ^ 123)*31 + start + (7 if swap_ok else 3)) & MAX
            complete = all(i+6 <= n for i in range(start, stop, 6))
            yield 'final_worker_words',data,b'',start,stop,(field*31 + pos + (7 if complete else 3)) & MAX
            published = stop+31 if complete else start+13
            yield 'published_rows',data,b'',start,stop,published & MAX

def run(dest):
    source = HERE/'cases.vive'
    names = ('text_equal','prefix_exit','observed','read_fields','read_six','alternate',
             'alternate_observed','counter_exits','records_fit','last_field',
             'published_rows','last_record','record_swap','retained_read','final_worker_words')
    rust = CORE / 'tools/rust_host.py'
    entries = [arg for name in names for arg in (source, name, dest / f'{name}.rs')]
    subprocess.run([rust, 'export-many', '--lib-dir', dest, *entries], cwd=CORE, check=True)
    rows = list(cases())
    a,b=bytes.fromhex('0080ff010203'),bytes.fromhex('00223344ff')
    for i,n in ((0,0),(1,1),(3,0),(4,0),(0,2),(2**64-1,0),(0,2**64-1)):
        expected = (int.from_bytes(a[i:i+3],'big') ^ int.from_bytes(b[n:n+4],'little')
                    if i+3<=len(a) and n+4<=len(b) else 'err')
        rows.append(('read_fields',a,b,i,n,expected))
    for i,n in ((0,0),(0,5),(1,6),(9,3)):
        rows.append(('alternate',b'',b'',i,n,max(i,n)))
        rows.append(('alternate_observed',b'',b'',i,n,9+max(n-i,0)//2))
        rows.append(('counter_exits',b'',b'',i,n,max(i,n) if i==0 else max(i,n)^255))
    def enc(value):return ','.join(map(str,value)) if value else '-'
    frames=dest/'frames.txt'
    with frames.open('w') as out:
        for name,a,b,i,n,y in rows:print(name,enc(a),enc(b),i,n,y,file=out)

    driver='\n'.join('mod '+name+';' for name in names)+'''
fn bytes(s: &str) -> Vec<u8> {
    if s == "-" { vec![] } else { s.split(',').map(|x| x.parse().unwrap()).collect() }
}
fn main() {
    let path = std::env::args().nth(1).unwrap();
    for row in std::fs::read_to_string(path).unwrap().lines() {
        let fields: Vec<_> = row.split_whitespace().collect();
        let (a,b) = (bytes(fields[1]),bytes(fields[2]));
        let (i,n) = (fields[3].parse().unwrap(),fields[4].parse().unwrap());
        let actual = match fields[0] {
            "text_equal" => text_equal::evaluate(&a,&b),
            "prefix_exit" => prefix_exit::evaluate(&a,&b,i,n),
            "observed" => observed::evaluate(&a,&b,i,n),
            "read_fields" => read_fields::evaluate(&a,&b,i,n),
            "read_six" => read_six::evaluate(&a,&b,i,n),
            "alternate" => alternate::evaluate(&a,&b,i,n),
            "alternate_observed" => alternate_observed::evaluate(&a,&b,i,n),
            "counter_exits" => counter_exits::evaluate(&a,&b,i,n),
            "records_fit" => records_fit::evaluate(&a,&b,i,n),
            "last_field" => last_field::evaluate(&a,&b,i,n),
            "last_record" => last_record::evaluate(&a,&b,i,n),
            "record_swap" => record_swap::evaluate(&a,&b,i,n),
            "retained_read" => retained_read::evaluate(&a,&b,i,n),
            "final_worker_words" => final_worker_words::evaluate(&a,&b,i,n),
            "published_rows" => published_rows::evaluate(&a,&b,i,n),
            _ => unreachable!(),
        };
        let expected = if fields[5] == "err" { None } else { Some(fields[5].parse().unwrap()) };
        assert_eq!(actual,expected,"{row}");
    }
}
'''
    (dest/'main.rs').write_text(driver)
    subprocess.run([rust, "rustc", "-L", dest, '--edition=2021','-Copt-level=3',dest/'main.rs','-o',dest/'run'],check=True)
    subprocess.run([dest/'run',frames],check=True)
    print(len(rows),'borrowed Rust frames',flush=True)
    subprocess.run(['lake','env','lean','--run',HERE/'Reference.lean',source,frames],cwd=CORE,check=True)
    native_records(dest, source, rows)
    large = dest/'large-counter-frames.txt'
    large.write_text(f'alternate - - 31 4294967295 4294967295\nalternate - - 4294967295 {MAX} {MAX}\n')
    subprocess.run([dest/'run',large],check=True,timeout=5)
    c = dest/'alternate.c'
    with c.open('wb') as out:
        subprocess.run([CORE/'.lake/build/bin/nativeC','export',source,'alternate','vive_alternate'],
                       cwd=CORE,stdout=out,check=True)
    subprocess.run([os.environ.get('CC','cc'),'-std=c11','-O2','-I',CORE/'runtime',
                    c,HERE/'counter.c','-o',dest/'counter'],check=True)
    subprocess.run([dest/'counter'],check=True,timeout=5)
    print('2 full-width Rust and 3 native C counter frames',flush=True)

def native_records(dest, source, rows):
    names = ('records_fit', 'last_field', 'last_record', 'published_rows', 'record_swap', 'retained_read', 'final_worker_words')
    generated = dest/'native-records'
    generated.mkdir()
    symbols = [part for name in names for part in (name, 'vive_'+name)]
    subprocess.run([CORE/'.lake/build/bin/nativeC', 'export-many', source, generated, *symbols], cwd=CORE, check=True)
    library = generated/'records.so'
    subprocess.run([os.environ.get('CC','cc'), '-std=c11', '-O2', '-shared', '-fPIC', '-I', CORE/'runtime',
                    *sorted(generated.glob('*.c')), '-o', library], check=True)
    lib = ctypes.CDLL(str(library))
    word = ctypes.c_uint64
    functions = {name: getattr(lib, 'vive_'+name) for name in names}
    for fn in functions.values():
        fn.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_char_p, ctypes.c_size_t, word, word, ctypes.POINTER(word)]
        fn.restype = ctypes.c_bool
    count = 0
    for name, a, b, i, n, expected in rows:
        if name in functions:
            result = word()
            assert functions[name](a,len(a),b,len(b),i,n,ctypes.byref(result)) and result.value == expected, (name,i,n)
            count += 1
    print(count,'native C record frames',flush=True)

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:run(Path(tmp))
