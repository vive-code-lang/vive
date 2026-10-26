#[allow(unused_mut)]
mod vive_cursor_forward {
    include!("vive_cursor_forward.rs");
}

impl vive_cursor_forward::Host for CursorNode {}

impl CursorNode {
    fn forward_step(&self, event: u64, row_id: Option<&str>) -> (u64, bool, bool) {
        let (_, action, has_next, has_prev) = vive_cursor_forward::evaluate::<Self>(
            self.state as u64,
            u64::from(self.index_seek_active),
            u64::from(self.after.is_some()),
            u64::from(self.limit.is_some()),
            self.limit.unwrap_or_default(),
            self.emitted,
            event,
            u64::from(row_id.is_some()),
            row_id.unwrap_or_default(),
            self.after.as_ref().map_or("", |cursor| cursor.doc_id.as_str()),
        );
        (action, has_next != 0, has_prev != 0)
    }

    async fn next_forward(&mut self) -> Result<bool> {
        const BEGIN: u64 = 0;
        const ROW: u64 = 1;
        const END: u64 = 2;
        const PULL: u64 = 0;
        const SEEK: u64 = 1;
        const EMIT: u64 = 2;
        const FINISH: u64 = 3;
        const DRAINED: u64 = 4;

        let mut step = self.forward_step(BEGIN, None);
        loop {
            match step {
                (action @ (PULL | SEEK), ..) => {
                    self.state = if action == SEEK {
                        CursorState::SkippingUntilAfter
                    } else {
                        CursorState::Collecting
                    };
                    step = if self.inner.next().await? {
                        let id = if action == SEEK {
                            self.inner.value().doc_id()
                        } else {
                            None
                        };
                        self.forward_step(ROW, id)
                    } else {
                        self.forward_step(END, None)
                    };
                }
                (EMIT, ..) => {
                    let doc = self.inner.value().deep_clone();
                    let map = self.inner.document_map();
                    if self.first_snapshot.is_none() {
                        self.first_snapshot =
                            Some(Self::snapshot_from_doc(&doc, map, &self.order_fields));
                    }
                    self.last_snapshot = Some(Self::snapshot_from_doc(&doc, map, &self.order_fields));
                    self.current_doc = doc;
                    self.emitted += 1;
                    return Ok(true);
                }
                (FINISH, next, prev) => {
                    self.has_next = next;
                    self.has_prev = prev;
                    self.state = CursorState::Drained;
                    self.finalize_page_info();
                    return Ok(false);
                }
                (DRAINED, ..) => return Ok(false),
                _ => unreachable!("unknown Vive forward cursor action"),
            }
        }
    }
}
