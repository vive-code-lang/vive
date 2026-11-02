use cid::Cid;
use std::{env, fs, hint::black_box, time::Instant};
#[cfg(not(feature="upstream"))]
#[cfg_attr(feature="value",path="value.rs")]
#[cfg_attr(not(feature="value"),path="pointer.rs")]
mod binding;

fn parse(input: &[u8]) -> Result<Cid, cid::Error> {
    #[cfg(feature="upstream")]
    { Cid::try_from(input) }
    #[cfg(not(feature="upstream"))]
    { binding::parse_cid(input) }
}

#[repr(C)]
struct Timespec { seconds: i64, nanos: i64 }
unsafe extern "C" { fn clock_gettime(clock: i32, time: *mut Timespec) -> i32; }

fn thread_ns() -> u64 {
    let mut time = Timespec { seconds: 0, nanos: 0 };
    assert_eq!(unsafe { clock_gettime(3, &mut time) }, 0);
    (time.seconds * 1_000_000_000 + time.nanos) as u64
}

#[unsafe(no_mangle)]
#[inline(never)]
fn cid_reader_window(inputs: &[Vec<u8>], repetitions: usize) -> u64 {
    let mut answer = 0u64;
    for _ in 0..repetitions {
        for row in inputs {
            let parsed = black_box(parse(black_box(row)));
            let value = match parsed {
                Ok(cid) => cid.codec() ^ cid.hash().code() ^ cid.hash().digest().len() as u64
                    ^ cid.hash().digest().first().copied().unwrap_or(0) as u64,
                Err(_) => 1,
            };
            answer = answer.wrapping_add(value);
        }
    }
    black_box(answer)
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let source = fs::read_to_string(&args[2]).unwrap();
    let mut inputs = Vec::new();
    for line in source.lines() {
        let fields: Vec<_> = line.split('\t').collect();
        let h=fields[2];
        let buf: Vec<u8> = if h=="-" { Vec::new() } else {
            (0..h.len()).step_by(2).map(|i|u8::from_str_radix(&h[i..i+2],16).unwrap()).collect()
        };
        let limit=fields[3].parse::<usize>().unwrap();
        inputs.push(buf[..limit].to_vec());
    }
    if args[1]=="check" {
        let mut ok=0;
        for row in &inputs {
            match (parse(row), Cid::try_from(row.as_slice())) {
                (Ok(a),Ok(b)) => { assert_eq!(a,b); ok+=1; }
                (Err(a),Err(b)) => assert_eq!(format!("{a:?}"),format!("{b:?}")),
                pair => panic!("{pair:?}"),
            }
        }
        println!("{} {ok} {}",inputs.len(),inputs.len()-ok);
        return;
    }
    let repetitions=args[3].parse::<usize>().unwrap();
    let cpu=thread_ns();
    let start=Instant::now();
    let sum=cid_reader_window(&inputs,repetitions);
    let elapsed=start.elapsed().as_nanos();
    let used=thread_ns()-cpu;
    println!("{} {sum} {elapsed} {used}",repetitions*inputs.len());
}

