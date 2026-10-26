include!("map.rs");

fn main() {
    use std::io::{self, Read};
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut lines = input.lines();
    let groups = groups_for(lines.next().unwrap().parse().unwrap()).unwrap();
    let mut data = vec![0; groups * 18];
    let mut map = Map { data: &mut data, mask: groups - 1, count: 0 };
    for line in lines {
        let mut fields = line.split_whitespace();
        let op = fields.next().unwrap();
        let mut word = || fields.next().unwrap().parse::<u64>().unwrap();
        let result = match op {
            "map_put" => map.put(word(), word()).map(|()| None),
            "map_get" => map.get(word()).map(Some),
            "map_erase" => map.erase(word()).map(Some),
            "map_len" => Ok(Some(map.count as u64)),
            _ => panic!("unknown operation"),
        };
        match result {
            Ok(Some(value)) => println!("ok {value}"),
            Ok(None) => println!("ok"),
            Err(()) => println!("err"),
        }
    }
    let mut bytes = Vec::with_capacity(data.len() * 8);
    for value in data {
        bytes.extend_from_slice(&value.to_le_bytes());
    }
    std::fs::write(std::env::var("MAP_DUMP").unwrap(), &bytes).unwrap();

    // A shortened owner cannot arise in the reserved lifecycle. Confirm a
    // failed payload write preserves the prior successful control-word write.
    let mut truncated = [0u64; 2];
    let mut map = Map { data: &mut truncated, mask: 0, count: 0 };
    assert_eq!(map.put(0, 12), Err(()));
    assert_eq!(map.count, 0);
    assert_eq!(truncated, [128, 0]);
}
