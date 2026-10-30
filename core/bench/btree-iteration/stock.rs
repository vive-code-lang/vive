use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead};

fn replay<I, F>(mut original: I, plan: &[u8], fork: usize, clone_ok: bool, observe: F) -> Vec<u64>
where
    I: ExactSizeIterator + DoubleEndedIterator + Clone,
    F: Fn(I::Item) -> (u64, u64),
{
    let mut words = vec![u64::from(clone_ok)];
    let mut copy = None;
    for (index, op) in plan.iter().enumerate() {
        if index == fork && clone_ok { copy = Some(original.clone()); }
        let selected = if op & 2 != 0 {
            copy.as_mut().unwrap_or(&mut original)
        } else { &mut original };
        let item = if op & 1 == 0 { selected.next() } else { selected.next_back() };
        let word = item.map_or(0, |value| {
            let (key, value) = observe(value);
            (1 << 63) | (value << 32) | (key << 16)
        });
        let remaining = selected.len();
        assert_eq!(selected.size_hint(), (remaining, Some(remaining)));
        words.push(word | remaining as u64);
    }
    words
}

fn decode(hex: &str) -> Vec<u8> {
    if hex == "-" { return Vec::new(); }
    (0..hex.len()).step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i+2],16).unwrap()).collect()
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut args = line.split_ascii_whitespace();
        let mode = args.next().unwrap();
        let fork: usize = args.next().unwrap().parse().unwrap();
        let _deny = args.next().unwrap();
        let keys = decode(args.next().unwrap());
        let plan = decode(args.next().unwrap());
        for fork_ok in [true, false] {
            let words = if mode == "0" {
                let tree: BTreeMap<_,_> = keys.iter().map(|&k|(k,k^90)).collect();
                replay(tree.iter(), &plan, fork, fork_ok, |(&k,&v)|(k.into(),v.into()))
            } else {
                let tree: BTreeSet<_> = keys.iter().copied().collect();
                replay(tree.iter(), &plan, fork, fork_ok, |&k|(k.into(),0))
            };
            for b in words.iter().flat_map(|v| v.to_le_bytes()) { print!("{b:02x}"); }
            print!(" ");
        }
        println!();
    }
}
