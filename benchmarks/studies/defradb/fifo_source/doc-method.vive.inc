proc doc_queue_push_back_window in q:Deque<DocOwned> item:DocOwned width:word ok q err q item
  call deque_push_back_window<DocOwned> q item width else refused
  drop width
  return ok
refused:
  drop width
  return err
end
