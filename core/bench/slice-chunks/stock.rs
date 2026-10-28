use std::io::{self,BufRead};

type Item=Box<[u64]>;

struct History<'a> {
    data: &'a [Item],
    views: Vec<String>,
    digest: u64,
}

impl History<'_> {
    fn open(&mut self, view: &[Item]) {
        let start=if view.is_empty() { String::from("-") } else {
            ((view.as_ptr() as usize-self.data.as_ptr() as usize)/std::mem::size_of::<Item>()).to_string()
        };
        self.views.push(format!("{start},{}",view.len()));
    }
    fn sum(&mut self, view: &[Item]) {
        self.digest=self.digest.wrapping_mul(33).wrapping_add(view.len() as u64);
        for key in view {
            for word in key.iter() {
                self.digest=self.digest.wrapping_mul(33).wrapping_add(*word);
            }
        }
    }
    fn drain<'a,I>(&mut self, it: &mut I, mut pattern:u64)
        where I: ExactSizeIterator<Item=&'a [Item]> + DoubleEndedIterator {
        loop {
            self.digest=self.digest.wrapping_mul(33).wrapping_add(it.len() as u64);
            let w=if pattern&1==0 { it.next() } else { it.next_back() };
            pattern >>= 1;
            let Some(w)=w else { break };
            self.open(w);
            self.sum(w);
        }
        assert!(it.next_back().is_none());
    }
}

fn trace([n,first,length,width,kind,bits]: [u64;6]) -> Option<(u64,Vec<String>)> {
    let full:Vec<Item>=(0..n).map(|i|Box::from([i,i^90])).collect();
    let data=full.get(first as usize..first.checked_add(length)? as usize)?;
    if width==0 {return None;}
    let width=width as usize;
    let mut h=History{data,views:vec![],digest:7};
    match kind {
        0=>h.drain(&mut data.chunks(width),bits),
        1=>h.drain(&mut data.rchunks(width),bits),
        2=>{
            let mut it=data.chunks_exact(width);
            let held=it.remainder(); h.open(held);
            h.drain(&mut it,bits);
            let tail=it.remainder(); h.open(tail); h.sum(held); h.sum(tail);
        }
        3=>{
            let mut it=data.rchunks_exact(width);
            let held=it.remainder(); h.open(held);
            h.drain(&mut it,bits);
            let tail=it.remainder(); h.open(tail); h.sum(held); h.sum(tail);
        }
        _=>unreachable!(),
    }
    Some((h.digest,h.views))
}

fn main() {
    // Vive uses an ordinary refusal for the four panicking zero-width Rust calls.
    let hook=std::panic::take_hook();
    std::panic::set_hook(Box::new(|_|{}));
    let sample=[0u64;1];
    for failed in [
        std::panic::catch_unwind(|| sample.chunks(0).len()).is_err(),
        std::panic::catch_unwind(|| sample.rchunks(0).len()).is_err(),
        std::panic::catch_unwind(|| sample.chunks_exact(0).len()).is_err(),
        std::panic::catch_unwind(|| sample.rchunks_exact(0).len()).is_err(),
    ] { assert!(failed); }
    std::panic::set_hook(hook);
    for line in io::stdin().lock().lines() {
        let args:Vec<u64>=line.unwrap().split_whitespace().map(|x|x.parse().unwrap()).collect();
        match trace(args.try_into().unwrap()) {
            Some((h,views))=>println!("1 {h} {}",views.join(" ")),None=>println!("0 0"),
        }
    }
}
