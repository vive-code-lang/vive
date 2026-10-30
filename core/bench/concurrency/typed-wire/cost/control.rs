// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::sync::mpsc::{sync_channel, Receiver};
use std::thread;

fn handoff(seed: u64) -> Option<u64> {
    let words = vec![seed];
    let (sender, receiver) = sync_channel::<Vec<u64>>(1);
    let (courier, incoming) = sync_channel::<Vec<Receiver<Vec<u64>>>>(1);
    let grant = vec![receiver];
    thread::scope(|scope| {
        let producer = thread::Builder::new().spawn_scoped(scope, move || {
            let sent = courier.send(grant);
            drop(courier);
            sent.is_ok() && sender.send(words).is_ok()
        }).ok()?;
        let receives = incoming.recv();
        drop(incoming);
        let result = receives.ok().and_then(|mut grant| {
            let receiver = grant.pop()?;
            let mut words = receiver.recv().ok()?;
            let mut value = 0;
            while let Some(word) = words.pop() {
                value ^= word;
            }
            Some(value)
        });
        producer.join().ok()?.then_some(())?;
        result
    })
}

#[no_mangle]
pub unsafe extern "C" fn rust_delegate(seed: u64, out: *mut u64) -> bool {
    if let Some(word) = handoff(seed) {
        unsafe { out.write(word) };
        true
    } else {
        false
    }
}
