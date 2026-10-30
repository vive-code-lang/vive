use std::{env, hint::black_box};

unsafe extern "C" {
    fn rotation_meter(active: u64) -> bool;
    fn vive_split_words(n: u64, mask: u64, kind: u64, alternate: u64, limit: u64, out: *mut u64) -> bool;
}

fn both<'a>(mut iter: impl DoubleEndedIterator<Item=&'a mut [u64]>, alternate: bool) -> u64 {
    let mut back = false;
    let mut visits = 0;
    while let Some(part) = if back { iter.next_back() } else { iter.next() } {
        part.reverse();
        visits += 1;
        back ^= alternate;
    }
    visits
}

fn bounded<'a>(iter: impl Iterator<Item=&'a mut [u64]>) -> u64 {
    iter.map(|part| part.reverse()).count() as u64
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let values: Vec<u64> = args[2..].iter().map(|s|s.parse().unwrap()).collect();
    let [n, mask, kind, alternate, limit] = values[..] else { panic!() };
    let result = if args[1] == "vive" {
        let mut result = 0;
        assert!(unsafe { vive_split_words(n, mask, kind, alternate, limit, &mut result) });
        result
    } else {
        let mut data: Vec<u64> = (1..=n).collect();
        let data = black_box(&mut data);
        let mask = black_box(mask);
        unsafe { rotation_meter(1) };
        let mut probes = 0u64;
        let pred = |x:&u64| { probes += 1; x & mask == 0 };
        let visits = match kind {
            0 => both(data.split_mut(pred), alternate!=0),
            1 => both(data.rsplit_mut(pred), alternate!=0),
            2 => both(data.split_inclusive_mut(pred), alternate!=0),
            3 => bounded(data.splitn_mut(limit as usize, pred)),
            4 => bounded(data.rsplitn_mut(limit as usize, pred)),
            5 => both(data.chunk_by_mut(|left, right| {
                probes += 1;
                left + 1 == *right && left & mask != 0
            }), alternate != 0),
            6 | 7 => {
                let edge = if alternate == 0 { 0 } else { n as usize / 4 };
                let iter = data[edge..n as usize-edge].chunk_by_mut(|left, right| {
                    probes += 1;
                    left + 1 == *right && left & mask != 0
                });
                if kind == 6 {
                    bounded(iter)
                } else {
                    bounded(iter.rev())
                }
            }
            8..=13 => {
                let mut rest = &mut data[..];
                let mut count = 0u64;
                while !rest.is_empty() && count < limit {
                    let take = rest.len().min(mask as usize);
                    match kind {
                        8 => rest.split_off_mut(..take).unwrap().reverse(),
                        9 => rest.split_off_mut(..=take-1).unwrap().reverse(),
                        10 => {
                            let start = rest.len()-take;
                            rest.split_off_mut(start..).unwrap().reverse();
                        }
                        11 => *rest.split_off_first_mut().unwrap() += 1,
                        12 => *rest.split_off_last_mut().unwrap() += 1,
                        _ if count & 1 == 0 => *rest.split_off_first_mut().unwrap() += 1,
                        _ => *rest.split_off_last_mut().unwrap() += 1,
                    }
                    count += 1;
                }
                count
            }
            _ => unreachable!(),
        };
        black_box(&*data);
        unsafe { rotation_meter(0) };
        data.iter().rev().fold(probes*33 + visits, |h,x| h.wrapping_mul(33).wrapping_add(*x))
    };
    println!("{result}");
}
