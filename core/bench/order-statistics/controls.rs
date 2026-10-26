fn rank(n: u64, mode: u64, i: u64) -> u64 {
    let x = i.wrapping_mul(11400714819323198485);
    let mixed = x ^ (x >> 27);
    match mode { 0 => mixed, 1 => (mixed >> 48) & 31, 2 => i, _ => n-i-1 }
}

#[derive(Default)]
struct Digest { sorted: u64, low: u64, low_xor: u64, pivot: u64, high: u64, high_xor: u64 }

impl Digest {
    fn observe(&mut self, select: bool, i: usize, nth: usize, score: u64) {
        if !select { self.sorted = self.sorted.wrapping_mul(33).wrapping_add(score); }
        else if i < nth { self.low = self.low.wrapping_add(score); self.low_xor ^= score; }
        else if i == nth { self.pivot = score; }
        else { self.high = self.high.wrapping_add(score); self.high_xor ^= score; }
    }
    fn finish(self) -> u64 {
        [self.low,self.low_xor,self.pivot,self.high,self.high_xor].into_iter()
            .fold(self.sorted, |h,x| h.wrapping_mul(33).wrapping_add(x))
    }
}

fn work<T: Ord>(mut vec: Vec<T>, select: bool, score: impl Fn(&T) -> u64) -> u64 {
    let nth = vec.len()/2;
    if select {
        if !vec.is_empty() { vec.select_nth_unstable(nth); }
    } else {
        vec.sort_unstable();
    }
    let mut digest = Digest::default();
    for (i,v) in vec.into_iter().enumerate().rev() { digest.observe(select,i,nth,score(&v)); }
    digest.finish()
}

fn words(n: u64, mode: u64, select: bool) -> u64 {
    let vec = (0..n).map(|i| rank(n,mode,i)).collect();
    work(vec,select,|v| *v)
}
fn owners(n: u64, mode: u64, select: bool) -> u64 {
    let vec: Vec<Box<[u64]>> = (0..n).map(|i| {
        let k = rank(n,mode,i);
        Box::new([k,k ^ 90]) as Box<[u64]>
    }).collect();
    work(vec,select,|v| v[0].wrapping_mul(257).wrapping_add(v[1]))
}

#[no_mangle]
pub extern "C" fn run_sort_words(n:u64, mode:u64, out:&mut u64)->bool { *out=words(n,mode,false); true }
#[no_mangle]
pub extern "C" fn run_select_words(n:u64, mode:u64, out:&mut u64)->bool { *out=words(n,mode,true); true }
#[no_mangle]
pub extern "C" fn run_sort_owners(n:u64, mode:u64, out:&mut u64)->bool { *out=owners(n,mode,false); true }
#[no_mangle]
pub extern "C" fn run_select_owners(n:u64, mode:u64, out:&mut u64)->bool { *out=owners(n,mode,true); true }
