#[cfg(test)]
mod vive_having_cases {
    use super::*;
    use crate::bridge::{self, SqlStatement};
    use futures::TryStreamExt;

    fn input(case: &str, count: usize) -> (Vec<serde_json::Value>, Vec<String>, Vec<AggregateExpr>, String) {
        let long=format!("metric{}", "x".repeat(4096));
        let (columns, condition)=match case {
            "simple"=>("COUNT(*) AS n".to_string(),"COUNT(*) >= 3".to_string()),
            "and"=>("COUNT(*) AS n".into(),"COUNT(*) >= 3 AND COUNT(*) < 6".into()),
            "or"=>("COUNT(*) AS n".into(),"COUNT(*) = 1 OR COUNT(*) >= 6".into()),
            "nested"=>("COUNT(*) AS n".into(),"(COUNT(*) < 2 OR COUNT(*) >= 5) AND COUNT(*) != 6".into()),
            "none"=>("COUNT(*) AS n".into(),"COUNT(*) > 99".into()),
            "long"=>(format!("MAX({long}) AS maximum"),format!("MAX({long}) > 2 AND MAX({long}) <= 5")),
            _=>unreachable!(),
        };
        let sql=format!("SELECT team, {columns} FROM Scores GROUP BY team HAVING {condition}");
        let SqlStatement::GroupBy {group_columns,aggregates,having_filter,..}=bridge::sql_to_graphql(&sql).unwrap() else {panic!("not grouped")};
        let docs=(0..count).map(|i|serde_json::json!({"team":format!("g{i}"),"COUNT":i,"MAX":i})).collect();
        (docs,group_columns,aggregates,having_filter.unwrap())
    }
    fn encode(docs:&[serde_json::Value],cols:&[String],agg:&[AggregateExpr],condition:&str)->Vec<Vec<u8>>{
        let Response::Query(q)=encode_grouped_response(docs,cols,agg,Some(condition)).unwrap() else{panic!("not rows")};
        let all=futures::executor::block_on(q.data_rows.try_collect::<Vec<_>>()).unwrap();
        all.into_iter().map(|r|{assert_eq!(r.field_count,2);r.data.to_vec()}).collect()
    }
    #[test]
    fn selected_pg_rows() {
        let cases=[("simple",vec![3,4,5,6,7]),("and",vec![3,4,5]),("or",vec![1,6,7]),("nested",vec![0,1,5,7]),("none",vec![]),("long",vec![3,4,5])];
        let mut result=std::collections::BTreeMap::new();
        for (key,want) in cases {
            let (docs,cols,agg,filter)=input(key,8);
            let bytes=encode(&docs,&cols,&agg,&filter);
            let groups=bytes.iter().map(|row|{
                let len=i32::from_be_bytes(row[..4].try_into().unwrap()) as usize;
                let value=std::str::from_utf8(&row[4..4+len]).unwrap();
                value.strip_prefix("g").unwrap().parse::<usize>().unwrap()
            }).collect::<Vec<_>>();
            assert_eq!(groups,want,"{key}: {filter}");
            result.insert(key,(groups,bytes));
        }
        if let Ok(path)=std::env::var("VIVE_PG_OUTPUT"){
            std::fs::write(path,serde_json::to_string_pretty(&result).unwrap()).unwrap()
        }
    }
    #[test]
    #[ignore]
    fn timed_pg_rows() {
        let key=std::env::var("VIVE_PG_CASE").unwrap();
        let n:usize=std::env::var("VIVE_PG_REPS").unwrap().parse().unwrap();
        let (docs,cols,agg,filter)=input(&key,32);
        let warm=encode(&docs,&cols,&agg,&filter);
        let expected=warm.iter().map(Vec::len).sum::<usize>()*n;
        let mut count=0;let start=std::time::Instant::now();
        for _ in 0..n {
            let records=encode(std::hint::black_box(&docs),&cols,&agg,&filter);
            count+=records.iter().map(Vec::len).sum::<usize>();
        }
        let ns=start.elapsed().as_nanos();assert_eq!(count,expected);
        println!("VIVE_PG {ns} {n} {count}");
    }
}
