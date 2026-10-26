use db::{AutoCommitMutator, DbCollectionProvider, LensedAutoCommitFetcher, DB};
use document::{Document, NormalValue};
use query::document::DocumentMapping;
use query::mapper::Filter;
use query::planner::index_selection::ScanValueFilter;
use query::{DocMutator, QueryExecutor, QueryRequest, QueryRunner};
use schema::{CollectionVersion, FieldDescription, FieldKind};
use serde_json::json;
use std::sync::Arc;
use storage::RegolithStore;

#[test]
fn stored_documents_filter_then_paginate() {
    workers::block_on(async {
        let mut version = CollectionVersion::new(
            "Notes",
            "notes-v1",
            "notes-collection",
            vec![
                FieldDescription::new("1", "_docID", FieldKind::doc_id()),
                FieldDescription::new("2", "seq", FieldKind::int()),
                FieldDescription::new("3", "label", FieldKind::string()),
            ],
        );
        version.is_materialized = true;
        let db = Arc::new(DB::new(RegolithStore::in_memory().unwrap()).unwrap());
        db.create_collection(version).await.unwrap();

        let labels = [
            None, Some("É_One"), Some("é_one"), Some("ÉxOne"), Some("É_two"), Some(""),
        ];
        let docs = labels.iter().enumerate().rev().map(|(seq, label)| {
            let mut doc = Document::new();
            doc.set("seq", NormalValue::Int(seq as i64));
            if let Some(label) = label {
                doc.set("label", NormalValue::String((*label).into()));
            }
            doc
        }).collect();
        AutoCommitMutator::new(db.clone())
            .create_many("Notes", docs)
            .await
            .unwrap();
        let runner = QueryRunner::with_provider(
            LensedAutoCommitFetcher::new(db.clone()),
            DbCollectionProvider::new_arc(db),
        );

        let pages: &[(&str, &[usize])] = &[
            (r#"filter: {label: {_like: "É_%"}}"#, &[1, 4]),
            (r#"filter: {label: {_ilike: "é_%%"}}, offset: 1, limit: 1"#, &[2]),
            (r#"filter: {label: {_nlike: "É_%"}}"#, &[0, 2, 3, 5]),
            (r#"filter: {label: {_nilike: "é_%"}}"#, &[0, 3, 5]),
            (r#"filter: {label: {_like: ""}}"#, &[5]),
            (r#"filter: {label: {_like: "%"}}, offset: 0, limit: 0"#, &[1, 2, 3, 4, 5]),
            (r#"filter: {label: {_like: "%"}}, offset: 3"#, &[4, 5]),
            (r#"filter: {label: {_like: "%"}}, offset: 8, limit: 1"#, &[]),
        ];
        for &(args, sequences) in pages {
            let request = format!(
                "{{ page: Notes(order: {{seq: ASC}}, {args}) {{ seq text: label }} }}"
            );
            let response = runner.execute(QueryRequest::new(request)).await;
            assert!(response.errors.is_empty(), "{args}: {:?}", response.errors);
            let expected: Vec<_> = sequences.iter()
                .map(|&seq| json!({"seq": seq, "text": labels[seq]}))
                .collect();
            assert_eq!(response.data, Some(json!({"page": expected})), "{args}");
        }

        let invalid = runner
            .execute(QueryRequest::new("{ Notes(filter: {label: {_like: 7}}) { seq label } }"))
            .await;
        assert_eq!(invalid.errors.len(), 1, "{:?}", invalid.errors);
        assert!(
            invalid.errors[0].message.contains("_like requires string pattern"),
            "{:?}", invalid.errors
        );
    }).unwrap();
}

#[test]
fn negated_pattern_keeps_null_in_a_residual_filter_but_skips_it_in_an_index_scan() {
    let residual = Filter::from_conditions(
        [("label".into(), json!({"_nlike": "É_%"}))].into_iter().collect()
    );
    let mut mapping = DocumentMapping::new();
    mapping.add(0, "label");
    let indexed = ScanValueFilter::Nlike("É_%".into());
    for (json_value, index_value) in [
        (json!(null), NormalValue::Null),
        (json!(7), NormalValue::Int(7)),
    ] {
        assert!(residual.matches(&[Some(json_value)], &mapping).unwrap());
        assert!(!indexed.matches_value(&index_value));
    }
    assert!(indexed.matches_value(&NormalValue::String("ÉxOne".into())));
}
