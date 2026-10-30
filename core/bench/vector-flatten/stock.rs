use std::{cell::RefCell, io::{self, BufRead}, rc::Rc};

type Releases = Rc<RefCell<Vec<(usize, u64)>>>;
struct Ticket { ordinal: usize, value: Box<u64>, releases: Releases }
impl Drop for Ticket {
    fn drop(&mut self) { self.releases.borrow_mut().push((self.ordinal, *self.value)); }
}

fn compare<const N: usize>(target: usize, cap: usize, bad: usize, denied: usize)
    -> (Option<u64>, usize, [usize; 6], Vec<(usize,u64)>) {
    let releases = Releases::default();
    let mut attempts = 0;
    let mut allocate = || {
        let id = attempts;
        attempts += 1;
        (id != denied).then_some(id)
    };
    let mut out = [0; 6];
    let result = (|| {
        cap.checked_mul(N)?;
        let mut rows = Vec::<[Ticket; N]>::new();
        if N != 0 && cap != 0 {
            allocate()?;
            rows.try_reserve_exact(cap).unwrap();
        }
        let mut status = 1;
        'build: for index in 0..target {
            let size = N + usize::from(index+1 == bad);
            let mut donor = Vec::<Ticket>::new();
            if size != 0 {
                if allocate().is_none() { status = 3; break; }
                donor.try_reserve_exact(size).unwrap();
            }
            for i in 0..size {
                let Some(ordinal) = allocate() else {
                    while let Some(item) = donor.pop() { drop(item); }
                    status = 3;
                    break 'build;
                };
                donor.push(Ticket { ordinal, value: Box::new(((index+i)&1) as u64), releases: releases.clone() });
            }
            let row: [Ticket; N] = match donor.try_into() {
                Ok(row) => row,
                Err(mut donor) => {
                    while let Some(item) = donor.pop() { drop(item); }
                    status = 2;
                    break;
                }
            };
            if rows.len() == rows.capacity() {
                let capacity = if rows.is_empty() { 1 } else { 2*rows.capacity() };
                if allocate().is_none() {
                    for item in row.into_iter().rev() { drop(item); }
                    status = 4;
                    break;
                }
                rows.try_reserve_exact(capacity - rows.len()).unwrap();
            }
            rows.push(row);
        }
        out[0] = rows.len();
        out[1] = rows.capacity();
        if let Some(last) = rows.last() {
            out[2] = last.len();
            if let Some(item) = last.first() { out[3] = *item.value as usize; }
        }
        let address = rows.as_ptr().cast::<Ticket>();
        let mut flat = rows.into_flattened();
        assert_eq!(address, flat.as_ptr());
        out[4] = flat.len();
        out[5] = flat.capacity();
        while let Some(item) = flat.pop() { drop(item); }
        Some(status)
    })();
    (result, attempts, out, releases.take())
}

fn main() {
    for line in io::stdin().lock().lines() {
        let args: Vec<usize> = line.unwrap().split_whitespace().map(|v|v.parse().unwrap()).collect();
        let [width,n,cap,bad,deny] = args[..] else { panic!() };
        let (result, attempts, frame, events) = match width {
            0 => compare::<0>(n,cap,bad,deny),
            1 => compare::<1>(n,cap,bad,deny),
            2 => compare::<2>(n,cap,bad,deny),
            3 => compare::<3>(n,cap,bad,deny),
            _ => unreachable!(),
        };
        print!("{} {} {attempts}",usize::from(result.is_some()),result.unwrap_or(0));
        for v in frame { print!(" {v}"); }
        for (id,payload) in events { print!(" {id}:{payload}"); }
        println!();
    }
}
