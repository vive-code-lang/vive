use defra_core::block::generate_cid_from_bytes;
use std::{env, fs, hint::black_box};

unsafe extern "C" {
    fn wall_ns() -> u64;
    fn cpu_ns() -> u64;
}

fn main() {
    let mut args = env::args().skip(1);
    let input = fs::read(args.next().unwrap()).unwrap();
    let reps: usize = args.next().unwrap().parse().unwrap();
    let expected = "bafyreif4yfkwyuo56dpvnp22y2sx73yrkih2pczacbkbqm6hkchkzaklxq";
    let mut cid = generate_cid_from_bytes(&input).unwrap();
    assert_eq!(cid.to_string(), expected);
    for _ in 0..1024 {
        cid = black_box(generate_cid_from_bytes(black_box(&input)).unwrap());
    }
    assert_eq!(cid.to_string(), expected);
    let start = unsafe { wall_ns() };
    let cpu = unsafe { cpu_ns() };
    for _ in 0..reps {
        cid = black_box(generate_cid_from_bytes(black_box(&input)).unwrap());
    }
    let cpu = unsafe { cpu_ns() } - cpu;
    let wall = unsafe { wall_ns() } - start;
    assert_eq!(cid.to_string(), expected);
    println!("{{\"cid\":\"{}\",\"sha\":{},\"bytes\":{},\"warmups\":1024,\"iterations\":{},\"cpu_ns\":{},\"wall_ns\":{}}}",
        cid, std::is_x86_feature_detected!("sha"), input.len(), reps, cpu, wall);
}
