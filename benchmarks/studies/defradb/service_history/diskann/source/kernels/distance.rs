use db::index::vector::engine::{diskann::codec, ivf};
use db::index::vector::quantize::{ProductQuantizer, Quantizer};
use defra_core::vector::Metric;
use std::{collections::BTreeMap, env, fs, hint::black_box, mem::size_of_val, time::Instant};

unsafe extern "C" {
    fn vive_pq_distance(table: *const u8, bytes: usize, code: *const u8, n: usize, m: u64, out: *mut u64) -> bool;
    fn vive_old(table: *const u8, bytes: usize, code: *const u8, n: usize, m: u64, out: *mut u64) -> bool;
    fn vive_direct_old(table: *const u8, bytes: usize, code: *const u8, n: usize, m: u64, out: *mut u64) -> bool;
    fn vive_direct_new(table: *const u8, bytes: usize, code: *const u8, n: usize, m: u64, out: *mut u64) -> bool;
    fn cpp_distance(table: *const f32, entries: usize, code: *const u8, n: usize, m: usize) -> f64;
    fn cpp_rows(table: *const f32, entries: usize, code: *const u8, n: usize, m: usize) -> f64;
}
fn score(call: unsafe extern "C" fn(*const u8,usize,*const u8,usize,u64,*mut u64) -> bool, table: &[f32], code: &[u8], m: usize) -> f64 {
    let mut bits = 0u64;
    let ok = unsafe { call(table.as_ptr().cast(), size_of_val(table), code.as_ptr(), code.len(), m as u64, &mut bits) };
    assert!(ok);
    f64::from_bits(bits)
}
fn vive(table: &[f32], code: &[u8], m: usize) -> f64 {
    score(vive_pq_distance,table,code,m)
}
#[inline(never)]
fn rust_rows(table: &[f32], code: &[u8], m: usize) -> f64 {
    let used = code.len().min(m);
    if let Some(rows) = table.as_chunks::<256>().0.get(..used) {
        rows.iter().zip(code).fold(0.0, |sum,(row,&at)| sum + row[usize::from(at)] as f64)
    } else {
        code.iter().take(used).enumerate().filter_map(|(j,&at)| table.get(j*256+usize::from(at))).fold(0.0, |sum,&v| sum + v as f64)
    }
}
fn cxx(table: &[f32], code: &[u8], m: usize, rows: bool) -> f64 {
    unsafe {
        let op = if rows { cpp_rows } else { cpp_distance };
        op(table.as_ptr(),table.len(),code.as_ptr(),code.len(),m)
    }
}
fn traverse<G: Fn(&[f32], &[u8]) -> f64>(tables: &[Vec<f32>], codes: &[Vec<u8>], reps: usize, score: G) -> (u64, usize, u64) {
    let start=Instant::now(); let mut sum=0u64;
    for _ in 0..reps {
        for table in black_box(tables) {
            for code in black_box(codes) {
                sum=sum.wrapping_add(score(table,code).to_bits());
            }
        }
    }
    (start.elapsed().as_nanos() as u64, reps*tables.len()*codes.len(), black_box(sum))
}
fn main() {
    let args: Vec<_> = env::args().collect();
    let bytes=fs::read(&args[1]).unwrap();
    let mut input=bytes.as_slice();
    let mut books=BTreeMap::new(); let mut trained=None; let mut codes=Vec::new(); let mut queries=Vec::new();
    while !input.is_empty() {
        let tag=input[0]; let kn=u32::from_le_bytes(input[1..5].try_into().unwrap()) as usize;
        let vn=u32::from_le_bytes(input[5..9].try_into().unwrap()) as usize;
        let key=&input[9..9+kn]; let val=&input[9+kn..9+kn+vn]; input=&input[9+kn+vn..];
        match tag {
            codec::TRAINED => trained=Some(codec::decode_trained(val).unwrap()),
            codec::CODEBOOK => { books.insert(u32::from_be_bytes(key.try_into().unwrap()),ivf::decode_centroids(val).unwrap()); },
            codec::CODE => codes.push(val.to_vec()),
            3 => queries.push(ivf::decode_vector(val).unwrap()),
            _ => {}
        }
    }
    let meta=trained.unwrap(); let pq=ProductQuantizer::from_books(meta.dimensions as usize,books.into_values().collect()).unwrap();
    if args[2]=="table-clock" {
        let prepared: Vec<_> = queries.iter().map(|q|Metric::Cosine.prepare(q)).collect();
        let reps:usize=args[3].parse().unwrap();let mut bits=0u64;
        let start=Instant::now();
        for _ in 0..reps {
            for query in &prepared {
                let table=black_box(pq.distance_table(black_box(query)));
                bits=bits.wrapping_add(table[0].to_bits() as u64);
            }
        }
        println!("{} {} {}", start.elapsed().as_nanos(), reps*prepared.len(), bits);
        return;
    }
    let m=pq.m(); let tables: Vec<_>=queries.iter().map(|q| pq.distance_table(&Metric::Cosine.prepare(q))).collect();
    if args[2] == "ieee-grade" {
        let words: [u32; 16] = [0,0x80000000,1,0x80000001,0x007fffff,0x00800000,0x7f7fffff,
            0xff7fffff,0x3f800000,0xbf800000,0x7f800000,0xff800000,0x7fc00001,0xffc04567,0x7f800012,0xff812345];
        let mut count=0;let mut differing_payloads=0;
        let code = [0u8;8];
        for &a in &words {
            for &b in &words {
                let mut table=vec![0.0f32;2048];
                for (i,c) in [a,b,b,a,a,b,b,a].into_iter().enumerate() { table[256*i]=f32::from_bits(c); }
                for n in [1,2,3,7,8] {
                    let base=std::hint::black_box(pq.distance(&table,&code[..n]));
                    for call in [vive_pq_distance,vive_old,vive_direct_old,vive_direct_new] {
                        let new=score(call,&table,&code[..n],m);
                        if base.to_bits()!=new.to_bits() {
                            assert!(base.is_nan() && new.is_nan(),"numeric difference {a:x} {b:x} {n}: {base} {new}");
                            differing_payloads+=1;
                        }
                        count+=1;
                    }
                }
            }
        }
        println!("{count} comparisons; {differing_payloads} differing NaN payloads");
        return;
    }
    if args[2]=="pack" {
        let mut out=Vec::new();
        for value in [tables.len(), codes.len(), m, tables[0].len()] {out.extend((value as u64).to_le_bytes());}
        for table in &tables {for value in table {out.extend(value.to_le_bytes());}}
        for code in &codes {assert_eq!(code.len(),m);out.extend(code);}
        fs::write(&args[3],out).unwrap();
        return;
    }
    if args[2]=="grade" {
        let mut real=0; let mut partial=0;
        for table in &tables {
            for code in &codes {
                let stock=pq.distance(table,code).to_bits();
                for hit in [score(vive_old,table,code,m), score(vive_direct_old,table,code,m), score(vive_direct_new,table,code,m), vive(table,code,m),rust_rows(table,code,m),cxx(table,code,m,false),cxx(table,code,m,true)] {
                    assert_eq!(hit.to_bits(),stock);
                }
                real+=1;
            }
        }
        for code in &codes[..64] {
            for end in [0,1,63,255,256,257,511,1536,2047,2048] {
                for cnt in [0,1,3,7,8,usize::MAX] {
                    let t=&tables[0][..end]; let want=pq.distance(t,&code[..cnt.min(code.len())]).to_bits();
                    for hit in [score(vive_old,t,code,cnt), score(vive_direct_old,t,code,cnt), score(vive_direct_new,t,code,cnt), vive(t,code,cnt),rust_rows(t,code,cnt),cxx(t,code,cnt,false),cxx(t,code,cnt,true)] {assert_eq!(hit.to_bits(),want);}
                    partial+=1;
                }
            }
        }
        println!("m={m} books={} tables={} table_entries={} codes={} exact_real_distances={real} short_table_or_count={partial}",meta.m,tables.len(),tables[0].len(),codes.len());
        return;
    }
    let reps=args[3].parse().unwrap();
    let (ns,n,sum)=match args[2].as_str() {
        "stock"=>traverse(&tables,&codes,reps,|t,c|pq.distance(t,c)),
        "vive"=>traverse(&tables,&codes,reps,|t,c|vive(t,c,m)),
        "old"=>traverse(&tables,&codes,reps,|t,c|score(vive_old,t,c,m)),
        "direct_old"=>traverse(&tables,&codes,reps,|t,c|score(vive_direct_old,t,c,m)),
        "direct_new"=>traverse(&tables,&codes,reps,|t,c|score(vive_direct_new,t,c,m)),
        "rust-rows"=>traverse(&tables,&codes,reps,|t,c|rust_rows(t,c,m)),
        "cpp"=>traverse(&tables,&codes,reps,|t,c|cxx(t,c,m,false)),
        "cpp-rows"=>traverse(&tables,&codes,reps,|t,c|cxx(t,c,m,true)),
        _=>panic!("unknown arm"),
    };
    println!("{ns} {n} {sum}");
}
