#![forbid(unsafe_code)]
use std::mem::MaybeUninit;

struct Duty(Box<[u64; 2]>);

impl Duty {
    fn new(tag: u64) -> Self {
        Self(Box::new([tag, tag ^ 90]))
    }

    fn tag(&self) -> u64 {
        assert_eq!(self.0[1], self.0[0] ^ 90);
        self.0[0]
    }
}

fn exchange(child: &mut [Duty], at: usize, replacement: &mut Duty) -> bool {
    if let Some(resident) = child.get_mut(at) {
        std::mem::swap(resident, replacement);
        true
    } else {
        false
    }
}

fn edit(root: &mut [Duty], mid: usize, li: usize, ri: usize, reverse: bool,
        first: &mut Duty, second: &mut Duty) -> u64 {
    let Some((left, right)) = root.split_at_mut_checked(mid) else { return 1 };
    if reverse {
        if !exchange(right, ri, second) { return 3 }
        if !exchange(left, li, first) { return 2 }
    } else {
        if !exchange(left, li, first) { return 2 }
        if !exchange(right, ri, second) { return 3 }
    }
    0
}

fn identities(root: &[Duty], first: &Duty, second: &Duty) -> [usize; 6] {
    let mut ids = [0; 6];
    for (id, item) in ids.iter_mut().zip(root.iter().chain([first, second])) {
        *id = item.0.as_ptr() as usize;
    }
    ids.sort_unstable();
    ids
}

#[no_mangle]
pub extern "C" fn stock_split(mid: u64, li: u64, ri: u64, selector: u64,
                             result: &mut MaybeUninit<u64>) -> bool {
    let mut root = Vec::from([11, 22, 33, 44].map(Duty::new));
    let (mut first, mut second) = (Duty::new(101), Duty::new(202));
    let backing = root.as_ptr();
    let original = identities(&root, &first, &second);
    let status = edit(&mut root, mid as usize, li as usize, ri as usize, selector >= 8,
                      &mut first, &mut second);
    assert_eq!(root.as_ptr(), backing);
    assert_eq!(identities(&root, &first, &second), original);
    let values = [root[0].tag(), root[1].tag(), root[2].tag(), root[3].tag(),
                  first.tag(), second.tag(), status];
    result.write(values[(selector & 7) as usize]);
    true
}
