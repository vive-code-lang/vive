use std::{env, fs, io::{BufWriter, Write}, path::PathBuf};

unsafe extern "C" {
    fn vive_wide_rows(data: *const u8, nbytes: usize, out: *mut u8, obytes: usize,
                 n: u64, cut: u64, fail: u64, result: *mut u64) -> bool;
    fn wide_begin(denial: i32);
    fn wide_attempts() -> u32;
    fn wide_calls() -> u32;
    fn wide_live() -> u32;
    fn wide_id(i: u32) -> u64;
}

fn mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

fn key(i: u64, shape: u64) -> u64 {
    match shape {
        byte @ 0..=7 => ((i.wrapping_mul(37) + 11) % 23) << (8*byte),
        8 => mix(i%131), 9 => !mix(i%131), 10 => u64::MAX,
        11 => ((i%3)<<56) | ((i%7)<<24) | (i%11),
        _ => mix(i),
    }
}

fn trial(input: &[u64], cut: usize, fail: u64, denial: i32) -> (u32,u32,&'static str) {
    let n = input.len();
    let mut result = u64::MAX;
    let mut actual = vec![[u64::MAX;2]; n];
    unsafe { wide_begin(denial); }
    let ok = unsafe { vive_wide_rows(input.as_ptr().cast(), n*8, actual.as_mut_ptr().cast(),
                                n*16, n as u64, cut as u64, fail, &mut result) };
    let attempts = unsafe { wide_attempts() };
    let calls = unsafe { wide_calls() };
    assert_eq!(unsafe { wide_live() }, 0);
    if !ok {
        assert_eq!(denial,0);
        assert_eq!(calls,0);
        return (attempts,calls,"setup-refused");
    }
    let mut original: Vec<_> = input.iter().enumerate().map(|(i,v)|[*v,i as u64]).collect();
    let failed_key = n-cut>1 && (cut as u64..n as u64).contains(&fail);
    let refused_alloc = denial >= 0 && (denial as u32) < attempts;
    let sorted = !failed_key && !refused_alloc;
    assert_eq!(result,u64::from(sorted));
    if sorted { original[cut..].sort_by_cached_key(|r| r[0]); }
    assert_eq!(actual,original,"cut={cut}, fail={fail}, denial={denial}");
    let expected = if n-cut<=1 || (refused_alloc && calls==0) { 0 }
        else if failed_key { fail as usize-cut+1 } else { n-cut };
    assert_eq!(calls as usize,expected);
    for j in 0..calls { assert_eq!(unsafe { wide_id(j) },cut as u64+j as u64); }
    (attempts,calls,if sorted {"sorted"} else {"sort-refused"})
}

fn main() {
    let report=PathBuf::from(env::args().nth(1).unwrap());
    let mut history=BufWriter::new(fs::File::create(report.with_extension("tsv")).unwrap());
    writeln!(history,"n\tshape\tcut\tprojection_refusal\tallocation_refusal\toutcome\tattempts\tprojections").unwrap();
    let mut cases=0;
    let mut denials=0;
    let mut projections=0u64;
    for n in [0usize,1,2,3,17,65,257,1031] {
        for shape in 0..13 {
            let input: Vec<_> = (0..n as u64).map(|i|key(i,shape)).collect();
            let mut cuts=vec![0,n/3,n]; cuts.sort_unstable(); cuts.dedup();
            for cut in cuts {
                for fail in [u64::MAX,cut as u64,(cut+(n-cut)/2) as u64] {
                    let mut compare=|denial| {
                        let (attempts,calls,outcome)=trial(&input,cut,fail,denial);
                        writeln!(history,"{n}\t{shape}\t{cut}\t{fail}\t{denial}\t{outcome}\t{attempts}\t{calls}").unwrap();
                        (attempts,calls)
                    };
                    let (attempts,calls)=compare(-1);
                    cases+=1; projections+=u64::from(calls);
                    if fail==u64::MAX {
                        for at in 0..attempts {
                            let (_,calls)=compare(at as i32);
                            denials+=1; projections+=u64::from(calls);
                        }
                    }
                }
            }
        }
    }
    let row=format!("{cases} normal, {denials} physical denials, {projections} projected IDs");
    println!("{row}");
    history.flush().unwrap();
    fs::write(report,row).unwrap();
}
