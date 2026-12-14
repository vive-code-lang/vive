// Copyright 2026 Vive contributors
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#![allow(dead_code, non_snake_case)]
mod api { include!(env!("VIVE_HOST_OWNED_API")); }
use api::*;
use host_owned_example as host;

fn accepted<O,E,I>(result: Call<O,E,I>) -> O {
    match result { Call::Success(value) => value, _ => panic!("unexpected refusal") }
}

fn refused<O,E,I>(result: Call<O,E,I>) -> E {
    match result { Call::Refused(value) => value, _ => panic!("expected worker refusal") }
}

fn main() {
    let (mut queue, _) = accepted(Queue::new(1));
    accepted(queue.push(host::value(1)));
    host::check(accepted(queue.front()).0, 1);
    let mut moved = vec![Some(queue)];
    let mut queue = moved.pop().unwrap().take().unwrap();
    let (value,) = accepted(queue.pop());
    host::check(&value, 1);
    drop(value);
    let () = refused(queue.pop());
    drop(queue);

    let (mut pair,) = accepted(Pair::prepare());
    accepted(pair.fill(host::value(2), host::value(3)));
    // Both cells occupied. The worker drops 4 and returns 5.
    let (second,) = refused(pair.fill(host::value(4), host::value(5)));
    host::check(&second, 5);
    let (first,) = accepted(pair.take_first());
    host::check(&first, 2);

    // Only the second cell is occupied. This refusal stores 2 and returns 5.
    let (second,) = refused(pair.fill(first, second));
    host::check(&second, 5);
    let (first,) = accepted(pair.take_first());
    host::check(&first, 2);
    drop((first, second));
    drop(pair);
    assert_eq!(host::drop_count(), 5);
    println!("queue and independent Pair completed; five values dropped");
}
