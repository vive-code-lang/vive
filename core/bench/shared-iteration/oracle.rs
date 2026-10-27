use std::collections::{HashMap, HashSet, LinkedList, VecDeque};
use std::io::{self, BufRead};

fn sequence<'a>(mut it: impl DoubleEndedIterator<Item=&'a [u64;2]> + ExactSizeIterator,
                pattern: u64, limit: u64) -> Vec<u64> {
    let mut rows = Vec::new();
    for i in 0..limit {
        let next = if (pattern >> (i % 64)) & 1 == 0 { it.next() } else { it.next_back() };
        let Some(&[k,g]) = next else { break };
        rows.extend([k,g,it.len() as u64]);
    }
    rows
}

fn observe(family: &str, n: u64, reserve: usize, edit: u64, pattern: u64, limit: u64) -> Vec<u64> {
    match family {
        "deque" => {
            let mut q: VecDeque<_> = VecDeque::with_capacity(reserve);
            q.extend((0..n).map(|i| [i, i ^ 90]));
            if n != 0 { q.rotate_left((edit % n) as usize); }
            sequence(q.iter(), pattern, limit)
        }
        "list" => {
            let mut q: LinkedList<_> = (0..n).map(|i| [i, i ^ 90]).collect();
            if n != 0 {
                for _ in 0..edit % n { let first = q.pop_front().unwrap(); q.push_back(first); }
            }
            sequence(q.iter(), pattern, limit)
        }
        "map" => {
            let mut m = HashMap::with_capacity(reserve);
            m.extend((0..n).map(|i| { let k=i*17+3; (k,[k,k^90]) }));
            if edit != 0 { m.retain(|k,_| ((k-3)/17)%4==0); }
            let mut pairs: Vec<_> = m.iter().map(|(&k,&[v,g])| { assert_eq!(k,v); [k,g] }).collect();
            pairs.sort();
            pairs.into_iter().flatten().collect()
        }
        "set" => {
            let mut s = HashSet::with_capacity(reserve);
            s.extend((0..n).map(|i| { let k=i*17+3; [k,k^90] }));
            if edit != 0 { s.retain(|[k,_]| ((k-3)/17)%4==0); }
            let mut pairs: Vec<_> = s.iter().copied().collect();
            pairs.sort();
            pairs.into_iter().flatten().collect()
        }
        _ => unreachable!()
    }
}
fn main() {
    let family=std::env::args().nth(1).unwrap();
    for line in io::stdin().lock().lines() {
        let a:Vec<u64>=line.unwrap().split_whitespace().map(|s|s.parse().unwrap()).collect();
        let row=observe(&family,a[0],a[1] as usize,a[2],a[3],a[4]);
        println!("{}",row.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
    }
}
