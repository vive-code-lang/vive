mod borrowed_cases;
mod text_cases;

fn search(args:[u64;4],raw:&[u8])->(usize,Option<Vec<u8>>) {
    borrowed_cases::compare(args,raw,|text,needle,mode,packed| {
        let forward=text.find(needle);
        let reverse=text.rfind(needle);
        let parts=if mode&1==0 {text.split_once(needle)} else {text.rsplit_once(needle)};
        let (left,right)=parts.unwrap_or(("",""));
        let mut frame=Vec::new();
        for field in [u64::from(parts.is_none()), forward.map_or(u64::MAX,|x|x as u64),
                      reverse.map_or(u64::MAX,|x|x as u64),u64::from(text.contains(needle)),
                      left.len() as u64,(left.len()+right.len()) as u64,mode,packed] {
            frame.extend_from_slice(&field.to_le_bytes());
        }
        frame.extend_from_slice(left.as_bytes());
        frame.extend_from_slice(right.as_bytes());
        frame
    })
}
fn main() {
    text_cases::run(search);
}
