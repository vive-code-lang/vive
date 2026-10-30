use std::{collections::VecDeque, io::{self, BufRead}};

fn history(cap: usize, n: usize, front: usize, repeats: usize, duplicates: usize) -> Vec<u64> {
    let mut deque = VecDeque::with_capacity(cap);
    for i in 0..n {
        let item = Box::new((if duplicates == 0 { i } else { i & 3 }) as u64 + 1);
        if i < front { deque.push_front(item) } else { deque.push_back(item) }
    }
    let geometry = |q: &VecDeque<Box<u64>>| {
        let (a, b) = q.as_slices();
        [q.capacity() as u64, a.len() as u64, b.len() as u64]
    };
    let original: Vec<_> = deque.iter().map(|item| (&**item as *const u64, **item)).collect();
    let mut image = geometry(&deque).to_vec();
    for _ in 0..repeats {
        let slice = deque.make_contiguous();
        assert_eq!(slice.len(), original.len());
    }
    image.extend(geometry(&deque));
    for (item, (address, value)) in deque.into_iter().zip(original) {
        assert_eq!((&*item as *const u64, *item), (address, value));
        image.push(*item);
    }
    image
}

fn main() {
    for line in io::stdin().lock().lines() {
        let args: Vec<_> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [cap,n,front,repeats,duplicates] = args[..] else { panic!("expected a deque shape") };
        let image = history(cap,n,front,repeats,duplicates);
        println!("{}", image.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
    }
}
