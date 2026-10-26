#[allow(unused_mut)]
mod backward_next {
    include!("vive_cursor_backward_next.rs");
}
#[allow(unused_mut)]
mod backward_row {
    include!("vive_cursor_backward_row.rs");
}
#[allow(unused_mut)]
mod backward_finish {
    include!("vive_cursor_backward_finish.rs");
}

impl backward_next::Host for CursorNode {}
impl backward_row::Host for CursorNode {}
impl backward_finish::Host for CursorNode {}

impl CursorNode {
    async fn next_backward(&mut self) -> Result<bool> {
        const FILL_INDEXED: u64 = 0;
        const FILL_SCANNED: u64 = 1;
        const EMIT: u64 = 2;
        const DRAIN: u64 = 3;
        loop {
            let state = match self.state {
                CursorState::Initial | CursorState::Collecting => 0,
                CursorState::Drained => 1,
                CursorState::SkippingUntilAfter => 2,
            };
            let (_, action) = backward_next::evaluate::<Self>(
                u64::from(self.buffer_populated),
                state,
                u64::from(self.index_seek_active),
                self.buffer.len() as u64,
            );
            let indexed = match action {
                FILL_INDEXED => Some(self.collect_indexed_backward().await?),
                FILL_SCANNED => {
                    self.collect_scanned_backward().await?;
                    None
                }
                EMIT => {
                    self.current_doc = self.buffer.pop_front().unwrap();
                    return Ok(true);
                }
                DRAIN => {
                    self.state = CursorState::Drained;
                    return Ok(false);
                }
                _ => unreachable!("SkippingUntilAfter is forward-only"),
            };
            self.finish_backward(indexed);
            self.buffer_populated = true;
        }
    }

    fn backward_row_action(
        indexed: bool,
        window: Option<usize>,
        count: usize,
        before: Option<&str>,
        id: Option<&str>,
    ) -> u64 {
        backward_row::evaluate::<Self>(
            u64::from(indexed),
            u64::from(window.is_some()),
            window.unwrap_or_default() as u64,
            count as u64,
            u64::from(before.is_some()),
            before.unwrap_or_default(),
            u64::from(id.is_some()),
            id.unwrap_or_default(),
        ).1
    }

    // Cancellation or a child error drops the indexed scan's locally collected rows.
    async fn collect_indexed_backward(&mut self) -> Result<Vec<Doc>> {
        const APPEND_LAST: u64 = 1;
        let window = self.limit.map(|limit| limit as usize + 1);
        let mut collected = Vec::new();
        while self.inner.next().await? {
            let count = collected.len();
            collected.push(self.inner.value().deep_clone());
            if Self::backward_row_action(true, window, count, None, None) == APPEND_LAST {
                break;
            }
        }
        Ok(collected)
    }

    // Cancellation or a child error leaves the forward scan's sliding window in the node.
    async fn collect_scanned_backward(&mut self) -> Result<()> {
        const APPEND_AND_EVICT: u64 = 2;
        const EXCLUDE_BOUNDARY: u64 = 3;
        let before = self.before.as_ref().map(|cursor| cursor.doc_id.clone());
        let window = self.limit.map(|limit| limit as usize + 1);
        while self.inner.next().await? {
            let value = self.inner.value();
            let id = before.as_ref().and_then(|_| value.doc_id());
            let action = Self::backward_row_action(
                false, window, self.buffer.len(), before.as_deref(), id,
            );
            if action == EXCLUDE_BOUNDARY {
                break;
            }
            self.buffer.push_back(value.deep_clone());
            if action == APPEND_AND_EVICT {
                self.buffer.pop_front();
            }
        }
        Ok(())
    }

    fn finish_backward(&mut self, indexed: Option<Vec<Doc>>) {
        let count = indexed.as_ref().map_or(self.buffer.len(), Vec::len);
        let (_, trim, has_prev, has_next) = backward_finish::evaluate::<Self>(
            u64::from(self.limit.is_some()), self.limit.unwrap_or_default(), count as u64,
            u64::from(self.before.is_some()), u64::from(self.has_prev),
        );
        self.has_prev = has_prev != 0;
        if let Some(mut collected) = indexed {
            collected.reverse();
            if trim != 0 {
                collected.remove(0);
            }
            for doc in collected {
                self.buffer.push_back(doc);
            }
        } else if trim != 0 {
            self.buffer.pop_front();
        }

        let map = self.inner.document_map();
        if let Some(first) = self.buffer.front() {
            self.first_snapshot = Some(Self::snapshot_from_doc(first, map, &self.order_fields));
        }
        if let Some(last) = self.buffer.back() {
            self.last_snapshot = Some(Self::snapshot_from_doc(last, map, &self.order_fields));
        }
        self.has_next = has_next != 0;
        self.finalize_page_info();
    }
}
