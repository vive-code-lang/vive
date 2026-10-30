mod borrowed_cases;
mod text_cases;

fn edges(args:[u64;4],raw:&[u8])->(usize,Option<Vec<u8>>) {
    borrowed_cases::compare(args,raw,|view,needle,mode,packed| {
        let start=view.starts_with(needle);
        let end=view.ends_with(needle);
        let stripped=if mode&1==0 {view.strip_prefix(needle)} else {view.strip_suffix(needle)};
        let bytes=stripped.unwrap_or("").as_bytes();
        let mut frame=Vec::new();
        for field in [u64::from(stripped.is_none()),u64::from(start),u64::from(end),mode&1,
                      packed,bytes.len() as u64,mode,0] {
            frame.extend_from_slice(&field.to_le_bytes());
        }
        frame.extend_from_slice(bytes);
        frame
    })
}
fn main() {
    text_cases::run(edges);
}
