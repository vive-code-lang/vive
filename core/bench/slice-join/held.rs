use std::cell::RefCell;
use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};

#[derive(Default)]
struct Trace {
    fail: usize,
    originals: Vec<(u64, usize)>,
    reads: Vec<u64>,
    copied: Vec<u64>,
    dropped: Vec<u64>,
}
thread_local! { static LOG: RefCell<Trace> = RefCell::new(Trace::default()); }

struct Held {
    payload: Box<[u64; 2]>,
    is_copy: bool,
}
impl Held {
    fn new(tag: u64) -> Self {
        let payload = Box::new([tag, tag ^ 90]);
        LOG.with_borrow_mut(|log| log.originals.push((tag,payload.as_ptr() as usize)));
        Self { payload, is_copy: false }
    }
}
impl Clone for Held {
    fn clone(&self) -> Self {
        let tag = self.payload[0];
        assert!(!self.is_copy && self.payload[1] == (tag ^ 90));
        let fail = LOG.with_borrow_mut(|log| {
            assert!(log.originals.contains(&(tag,self.payload.as_ptr() as usize)));
            log.reads.push(tag);
            log.reads.len()-1 == log.fail
        });
        if fail { panic!("selected clone refused"); }
        let payload = Box::new(*self.payload);
        assert_ne!(payload.as_ptr(),self.payload.as_ptr());
        LOG.with_borrow_mut(|log| log.copied.push(tag));
        Self { payload, is_copy: true }
    }
}
impl Drop for Held {
    fn drop(&mut self) {
        if self.is_copy {
            LOG.with_borrow_mut(|log| log.dropped.push(self.payload[0]));
        }
    }
}

fn main() {
    std::panic::set_hook(Box::new(|_| ()));
    for line in io::stdin().lock().lines() {
        let args: Vec<usize> = line.unwrap().split_whitespace().map(|v|v.parse().unwrap()).collect();
        let [mode,shape,n,first,count,gap,fail] = args[..] else { panic!() };
        LOG.with_borrow_mut(|log| *log=Trace{fail,..Trace::default()});
        let rows: Vec<Vec<Held>> = (0..n).map(|i|(0..(shape>>(2*i)&3))
            .map(|j|Held::new(((i+1)*256+j+1) as u64)).collect()).collect();
        let sep: Vec<Held> = (0..gap+2).map(|i|Held::new((16384+i+1) as u64)).collect();
        let Some(input) = first.checked_add(count).and_then(|end|rows.get(first..end)) else {
            println!("0"); continue;
        };
        let result = catch_unwind(AssertUnwindSafe(|| if mode==0 { input.concat() } else {input.join(&sep[1..1+gap])}));
        let phase = match result {
            Ok(output) => {
                LOG.with_borrow(|log| assert_eq!(output.iter().map(|v|v.payload[0]).collect::<Vec<_>>(),log.copied));
                drop(output);
                1
            }
            Err(_) => 2,
        };
        LOG.with_borrow(|log| {
            assert_eq!(log.dropped,log.copied);
            assert!(log.originals.iter().all(|(tag,ptr)| rows.iter().flatten().chain(&sep)
                .any(|v|v.payload[0]==*tag && v.payload.as_ptr() as usize==*ptr)));
            print!("1 {}",((log.copied.len() as u64)<<32) | ((log.reads.len() as u64)<<3) | phase);
            for id in &log.copied { print!(" {id}"); }
            println!();
        });
    }
}
