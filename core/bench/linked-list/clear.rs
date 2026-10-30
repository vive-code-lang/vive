use std::cell::RefCell;
use std::collections::LinkedList;
use std::io::{self, BufRead};

struct Item<'a> {
    words: Box<[u64; 2]>,
    released: &'a RefCell<Vec<u64>>,
}

impl Drop for Item<'_> {
    fn drop(&mut self) {
        self.released.borrow_mut().push(self.words[0]);
    }
}

fn history(n: u64, mode: u64, denied: Option<u64>) -> (Option<u64>, Vec<u64>) {
    let released = RefCell::new(Vec::new());
    let result = {
        let mut list = LinkedList::new();
        let mut h = 7u64;
        let fold = |h: &mut u64, v| *h = h.wrapping_mul(33).wrapping_add(v);
        let fill = |list: &mut LinkedList<_>, start, end| {
            for id in start..end {
                if denied == Some(id + 2) { return None; }
                let x = Item { words: Box::new([id, id ^ 90]), released: &released };
                if id & mode == 0 { list.push_back(x); } else { list.push_front(x); }
            }
            Some(())
        };
        let result = (|| {
            if matches!(denied, Some(0 | 1)) { return None; }
            fold(&mut h, list.is_empty() as u64);
            fill(&mut list, 0, n)?;
            let half = n / 2;
            for i in 0..half {
                let item = if (i ^ mode) & 1 == 0 { list.pop_front() } else { list.pop_back() }?;
                fold(&mut h, item.words[0]);
                fold(&mut h, item.words[1]);
            }
            fill(&mut list, n, n + half)?;
            fold(&mut h, list.is_empty() as u64);
            list.clear();
            list.clear();
            fold(&mut h, list.is_empty() as u64);
            fill(&mut list, n + half, n + 2 * half + 1)?;
            fold(&mut h, list.is_empty() as u64);
            list.clear();
            fold(&mut h, list.is_empty() as u64);
            Some(h)
        })();
        list.clear();
        result
    };
    (result, released.into_inner())
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        let n = fields.next().unwrap().parse().unwrap();
        let mode = fields.next().unwrap().parse().unwrap();
        let denied = fields.next().unwrap().parse::<i64>().unwrap();
        let (result, ids) = history(n, mode, u64::try_from(denied).ok());
        print!("{} {}", result.is_some() as u8, result.unwrap_or(0));
        for id in ids { print!(" {id}"); }
        println!();
    }
}
