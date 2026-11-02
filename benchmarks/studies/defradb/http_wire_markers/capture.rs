use cli::commands::client::http_client::HttpClient;

#[tokio::main(flavor = "current_thread")]
async fn main() {
    let url = std::env::args().nth(1).unwrap();
    let client = HttpClient::new(&url).unwrap();
    for collection in ["Users", "LedgerEntries", "ArchivedDocuments"] {
        for i in 0..8 {
            let id = format!("bae-c94acbfa-dd53-40d0-97f3-{i:012x}");
            let patch = format!(r#"[{{"op":"replace","path":"/name","value":"row-{i}"}}]"#);
            client.collection_update_doc(collection, &id, &patch).await.unwrap();
            client.collection_delete_doc(collection, &id).await.unwrap();
        }
    }
}
