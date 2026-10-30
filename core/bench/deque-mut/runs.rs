use std::{collections::VecDeque, io::{self, BufRead}};

struct Item {
    generation: usize,
    payload: Box<u64>,
}

fn history(n: usize, layout: usize, a: usize, b: usize, mode: usize, deny: usize) -> (usize, Vec<u64>, Vec<(usize,u64)>) {
    let cap = if n == 0 { 0 } else { n.next_power_of_two() };
    let mut deque = VecDeque::with_capacity(cap);
    for i in 0..n {
        let v = Item { generation: i+1, payload: Box::new(i as u64 + 1) };
        if layout == 1 && i % 2 == 1 { deque.push_front(v) } else { deque.push_back(v) }
    }
    if layout == 2 {
        if let Some(v) = deque.pop_front() { deque.push_back(v) }
    }
    let (left, right) = deque.as_mut_slices();
    let mut image = vec![(1<<16) | left.len() as u64, (2<<16) | right.len() as u64];
    let mut drops = Vec::new();
    let mut attempted = 0;
    for i in 0..3 {
        let side = (i & 1) ^ (mode & 1);
        let item = if side == 0 { left.get_mut(a) } else { right.get_mut(b) };
        let Some(item) = item else { image.push((4<<16) | side as u64); continue };
        let old = *item.payload;
        let next = old + 32 + i as u64;
        let address = &*item.payload as *const u64;
        let mut kind = 3;
        if mode & 2 == 0 {
            *item.payload = next;
            assert_eq!(address, &*item.payload);
        } else {
            if attempted == deny {
                kind = 5;
            } else {
                let new = Box::new(next);
                assert_ne!(address, &*new);
                drops.push((item.generation, old));
                item.payload = new;
                item.generation = n+attempted+1;
            }
            attempted += 1;
        }
        image.push((kind<<16) | old);
    }
    for item in deque {
        image.push((6<<16) | *item.payload);
        drops.push((item.generation, *item.payload));
    }
    (attempted, image, drops)
}

fn main() {
    for input in io::stdin().lock().lines() {
        let args: Vec<usize> = input.unwrap().split_whitespace().map(|n| n.parse().unwrap()).collect();
        let [n,layout,a,b,mode,deny] = args[..] else { panic!("expected a paired deque history") };
        let (attempted,image,drops) = history(n,layout,a,b,mode,deny);
        println!("{} {} | {}",attempted,image.iter().map(u64::to_string).collect::<Vec<_>>().join(" "),
                 drops.iter().map(|(id,tag)|format!("{id}:{tag}")).collect::<Vec<_>>().join(" "));
    }
}
