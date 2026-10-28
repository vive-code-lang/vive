# Shared operation contract

The test environment supplies the checked word-vector provider, not a
task-specific native helper. Acquisition with capacity zero makes an empty vector
without allocation; positive capacity allocates `capacity * 8` bytes. Pushing
into a full vector grows zero capacity to four, otherwise doubles it. A denied
allocation preserves the previous vector and every resident item. Push consumes
its passed item on success and returns it on refusal. Pop removes the last item;
empty pop refuses without an item. The item domain in these tasks is 0..63.

The provided drop/release consumes the vector and every remaining resident on
both ordinary exits. This exact word-vector implementation does not refuse
drop, but it is not a universal guarantee about arbitrary resource finalizers.
No error payload, inactive zero word or zero-valued failure is a trap marker.
The host records allocations, requested bytes, release counts and output words.
The observer can deny one selected allocation attempt. Do not special-case its
finite input tape or implement the vector algorithm in the observation driver.
