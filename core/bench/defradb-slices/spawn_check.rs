mod generated;

use generated::for_each_parallel;

extern "C" {
    fn permit_workers(n: u32);
    fn attempts() -> u32;
    fn successes() -> u32;
}

fn main() {
    let budget: u32 = std::env::args().nth(1).unwrap().parse().unwrap();
    let workers = std::thread::available_parallelism().unwrap().get();
    unsafe { permit_workers(budget) };

    // Uneven chunks and non-Copy slots. Every slot records every index it received.
    let mut slots = vec![Vec::new(); 8195];
    for_each_parallel(&mut slots, |index, slot| slot.push(index));
    for (i, slot) in slots.iter().enumerate() {
        assert_eq!(slot.as_slice(), [i]);
    }
    let (attempts, started) = unsafe { (attempts(), successes()) };
    if workers == 1 {
        assert_eq!(attempts, 0);
        println!("SKIP pthread refusal: only one worker available");
    } else if budget == 1 && workers == 2 {
        assert_eq!((attempts, started), (1, 1));
        println!("SKIP nested refusal: only two workers available");
    } else {
        assert_eq!(started, budget);
        assert!(attempts > started);
        println!("{workers} workers: {started} started, {} refused; 8195 indexed visits passed",
                 attempts - started);
    }
}

#[cfg(bad_visitors)]
fn retain_element() {
    let retained = std::sync::Mutex::new(None);
    for_each_parallel(&mut [1], |_, item| *retained.lock().unwrap() = Some(item));
}

#[cfg(bad_visitors)]
fn share_local_state() {
    let local = std::rc::Rc::new(1);
    for_each_parallel(&mut [0], |_, item| *item = *local);
}
