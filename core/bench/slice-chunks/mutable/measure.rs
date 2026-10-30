use std::{env, hint::black_box};

unsafe extern "C" {
    fn rotation_meter(active:u64) -> bool;
    fn vive_chunk_words(n:u64,width:u64,kind:u64,alternate:u64,result:*mut u64) -> bool;
}

fn run<'a>(it: &mut impl DoubleEndedIterator<Item=&'a mut [u64]>, alternate:bool) -> u64 {
    let mut back=false;
    let mut visits=0;
    while let Some(chunk) = if back { it.next_back() } else { it.next() } {
        chunk.reverse();
        visits+=1;
        back ^= alternate;
    }
    visits
}

fn endpoint<const N: usize>(words: &mut [u64], kind: u64) -> u64 {
    match kind {
        4 => words.first_chunk_mut::<N>().unwrap().reverse(),
        5 => words.last_chunk_mut::<N>().unwrap().reverse(),
        6 => {
            let (first, rest) = words.split_first_chunk_mut::<N>().unwrap();
            first.reverse();
            rest.reverse();
            return 2;
        }
        7 => {
            let (rest, last) = words.split_last_chunk_mut::<N>().unwrap();
            rest.reverse();
            last.reverse();
            return 2;
        }
        _ => unreachable!(),
    }
    1
}

fn indexed<const N: usize>(words: &mut [u64], kind: u64) -> u64 {
    if kind < 10 {
        let (rows, rest) = if kind == 9 {
            let (rest, rows) = words.as_rchunks::<N>();
            (rows, rest)
        } else {
            words.as_chunks::<N>()
        };
        let row = rows.get(rows.len()/2).map_or(&[][..], |r| &r[..]);
        return row.iter().chain(rest).fold(0u64, |sum, v| sum.wrapping_mul(33).wrapping_add(*v));
    }
    let (rows, rest) = if kind == 11 {
        let (rest, rows) = words.as_rchunks_mut::<N>();
        (rows, rest)
    } else {
        words.as_chunks_mut::<N>()
    };
    let mut visits = 1;
    if let Some(row) = rows.get_mut(rows.len()/2) {
        row.reverse();
        visits += 1;
    }
    rest.reverse();
    visits
}

fn main() {
    let args:Vec<_>=env::args().collect();
    let values:Vec<u64>=args[2..].iter().map(|v|v.parse().unwrap()).collect();
    let [n,width,kind,alternate]=values[..] else { panic!() };
    let result=if args[1]=="vive" {
        let mut digest=0;
        assert!(unsafe { vive_chunk_words(n,width,kind,alternate,&mut digest) });
        digest
    } else {
        let mut words:Vec<u64>=(0..n).map(|i|5*i+11).collect();
        let words=black_box(&mut words);
        let width=black_box(width as usize);
        unsafe { rotation_meter(1) };
        let visits=match kind {
            0=>run(&mut words.chunks_mut(width),alternate!=0),
            1=>run(&mut words.rchunks_mut(width),alternate!=0),
            2=>{
                let mut it=words.chunks_exact_mut(width);
                let count=run(&mut it,alternate!=0);
                it.into_remainder().reverse();
                count+1
            }
            3=>{
                let mut it=words.rchunks_exact_mut(width);
                let count=run(&mut it,alternate!=0);
                it.into_remainder().reverse();
                count+1
            }
            4..=7 => match width {
                0 => endpoint::<0>(words, kind),
                8 => endpoint::<8>(words, kind),
                1024 => endpoint::<1024>(words, kind),
                _ => unreachable!(),
            },
            8..=11 => match width {
                8 => indexed::<8>(words, kind),
                127 => indexed::<127>(words, kind),
                _ => unreachable!(),
            },
            _=>unreachable!()
        };
        black_box(&*words);
        unsafe { rotation_meter(0) };
        words.iter().rev().fold(visits,|h,x|h.wrapping_mul(33).wrapping_add(*x))
    };
    println!("{result}");
}
