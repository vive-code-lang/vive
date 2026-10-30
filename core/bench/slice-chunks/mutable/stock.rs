use std::io::{self, BufRead};

struct Trace {
    entries: u64,
    fail: u64,
    seen: u64,
}

impl Trace {
    fn visit(&mut self, chunk: &mut [u64]) -> bool {
        self.entries += 1;
        self.seen = self.seen.wrapping_mul(33).wrapping_add(chunk.len() as u64);
        for word in chunk {
            self.seen = self.seen.wrapping_mul(33).wrapping_add(*word);
            *word += self.entries;
            if self.entries == self.fail {
                return false;
            }
        }
        self.entries != self.fail
    }
}

fn walk<'a>(
    chunks: &mut (impl DoubleEndedIterator<Item = &'a mut [u64]> + ExactSizeIterator),
    trace: &mut Trace,
    mut pattern: u64,
    events: &mut [u64],
) -> u64 {
    for event in events {
        let len = chunks.len() as u64;
        let chunk = if pattern & 1 == 0 { chunks.next() } else { chunks.next_back() };
        let visited = chunk.is_some_and(|chunk| trace.visit(chunk));
        *event = 2 * len + u64::from(visited);
        pattern >>= 1;
    }
    chunks.len() as u64
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let args: Vec<u64> = line.split_whitespace().map(|word| word.parse().unwrap()).collect();
        let [n,width,kind,pattern,steps,fail,with_rest,denial] = args[..] else { panic!() };
        let steps = steps as usize;
        let mut frame = vec![0; 5 + steps + n as usize];
        let mut trace = Trace { entries: 0, fail, seen: 7 };
        let mut words: Vec<u64> = (0..n).map(|i| 5*i+11).collect();
        let allocated = u64::from(n != 0);
        if denial == 0 && n > 0 {
            println!("0 0 {allocated} {}", frame.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
            continue;
        }
        if width > 0 {
            frame[0]=1;
            let events = &mut frame[5..5+steps];
            let width=width as usize;
            let (remaining, rest) = match kind {
                0 => (walk(&mut words.chunks_mut(width), &mut trace, pattern, events), 2),
                1 => (walk(&mut words.rchunks_mut(width), &mut trace, pattern, events), 2),
                2 => {
                    let mut it=words.chunks_exact_mut(width);
                    let left=walk(&mut it, &mut trace, pattern, events);
                    (left, if with_rest==1 { u64::from(trace.visit(it.into_remainder())) } else { 2 })
                }
                3 => {
                    let mut it=words.rchunks_exact_mut(width);
                    let left=walk(&mut it, &mut trace, pattern, events);
                    (left, if with_rest==1 { u64::from(trace.visit(it.into_remainder())) } else { 2 })
                }
                _ => unreachable!()
            };
            frame[3]=rest;
            frame[4]=remaining;
        }
        frame[1]=trace.entries;
        frame[2]=trace.seen;
        frame[5+steps..].copy_from_slice(&words);
        let digest=words.iter().rev().fold(trace.seen, |h,x| h.wrapping_mul(33).wrapping_add(*x));
        print!("1 {digest} {allocated}");
        for word in frame { print!(" {word}"); }
        println!();
    }
}
