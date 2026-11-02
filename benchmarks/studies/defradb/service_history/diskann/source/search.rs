use db::index::vector::engine::ann::VectorIndexEngine;
use db::index::vector::engine::diskann::{CodeCache, DiskAnn, DiskAnnParams};
use db::index::vector::store::{MemoryNodeStore, VectorNodeStore};
use defra_core::vector::Metric;
use std::{env, fs, path::Path, sync::Arc, time::Instant};

const SEED: u64 = 0x0D15_CA11;
type Index = DiskAnn<MemoryNodeStore>;

fn index(store: MemoryNodeStore, cached: bool) -> Index {
    let params = DiskAnnParams {r: 24, l_build: 64, l_search: 64, m: 8,
        resident_codes: true, ..DiskAnnParams::default()};
    let db = DiskAnn::try_new(store, Metric::Cosine, params, SEED).unwrap();
    if cached { db.with_codes(Arc::new(CodeCache::default())) } else { db }
}

async fn restore(path: &Path, cached: bool) -> (Index, Vec<Vec<f32>>) {
    let bytes = fs::read(path).unwrap();
    let mut input = bytes.as_slice();
    let mut store = MemoryNodeStore::new();
    let mut queries = Vec::new();
    while let Some((kind, rest)) = input.split_first() {
        let (header, rest) = rest.split_first_chunk::<8>().unwrap();
        let (k, v) = header.split_first_chunk::<4>().unwrap();
        let (key, rest) = rest.split_at(u32::from_le_bytes(*k) as usize);
        let (value, rest) = rest.split_at(u32::from_le_bytes(v.try_into().unwrap()) as usize);
        match *kind {
            1 => store.put_node(storage::vector::decode_node(value).unwrap()).await.unwrap(),
            2 => store.put_meta(storage::vector::decode_meta(value).unwrap()).await.unwrap(),
            3 => queries.push(value.as_chunks::<4>().0.iter().map(|x| f32::from_le_bytes(*x)).collect()),
            tag => store.put_aux(tag, key, value).await.unwrap(),
        }
        input = rest;
    }
    (index(store, cached), queries)
}


async fn main_async(args: &[String]) {
    let path = Path::new(&args[1]);
    let (db, queries) = restore(path, args[2] == "cache").await;
    let grade = args[0] == "grade";
    for (i,query) in queries.iter().enumerate() {
        let answer = db.search(query, 10, None).await.unwrap();
        if grade {
            print!("{}", i);
            for hit in answer { print!("\t{}:{:016x}", hit.id.0, hit.distance.to_bits()); }
            println!();
        }
    }
    if grade {
        return;
    }
    let reps = args[3].parse::<usize>().unwrap();
    let start = Instant::now();
    let mut ids = 0u64;
    let mut bits = 0u64;
    for _ in 0..reps {
        for query in &queries {
            for hit in db.search(query, 10, None).await.unwrap() {
                ids = ids.wrapping_add(hit.id.0);
                bits = bits.wrapping_add(hit.distance.to_bits());
            }
        }
    }
    println!("{} {} {} {}", start.elapsed().as_nanos(), reps*queries.len(), ids, bits);
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    workers::block_on(main_async(&args)).unwrap();
}
