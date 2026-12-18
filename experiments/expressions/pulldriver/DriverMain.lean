import DriverEntry

set_option autoImplicit false
set_option warningAsError true

#eval show IO Unit from do
  if let some input ← IO.getEnv "PULL_REQUESTS" then
    for row in input.splitOn "\n" do
      StreamBlocks.Pull.Driver.submit row
