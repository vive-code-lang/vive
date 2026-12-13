// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
pub mod lookup {
    include!(env!("VIVE_LOOKUP_MODULE"));
}

use lookup::values::{Missing, Reply};

struct Access;
impl lookup::Host for Access {
    type Source = Option<u64>;
    fn source_ready(input: &Self::Source) -> bool { input.is_some() }
    fn source_count(input: &Self::Source) -> u64 { input.unwrap() }
}

fn main() {
    let read = |input| lookup::evaluate::<Access>(&input);
    assert!(matches!(read(None), Err(Missing::Denied)));
    assert!(matches!(read(Some(0)), Ok(Reply::Empty)));
    assert!(matches!(read(Some(u64::MAX)), Ok(Reply::Pair(255, u64::MAX))));
    let Reply::Count(item) = read(Some(42)).unwrap() else { panic!("expected count") };
    assert_eq!((item.count, item.codes.data), (42, [2, 5, 7]));
}
