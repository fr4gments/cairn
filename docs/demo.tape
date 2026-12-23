# Records docs/demo.gif with VHS (https://github.com/charmbracelet/vhs).
# From the repository root, with `cairn` in PATH:  vhs docs/demo.tape
# Works on a throwaway clone: your working tree and your index are not touched.

Output docs/demo.gif

Require cairn
Require git

Set Shell "bash"
Set FontSize 20
Set Width 1240
Set Height 640
Set Padding 24
Set Theme "Catppuccin Mocha"
Set TypingSpeed 35ms
Set Framerate 20

# Setup, not recorded: clone, private index, short prompt.
Hide
Type `cd "$(mktemp -d)" && git clone -q "$OLDPWD" cairn && cd cairn && export XDG_CACHE_HOME="$PWD/../cache" && cairn scan && PS1='\[\e[35m\]❯\[\e[0m\] ' && clear`
Enter
Sleep 3s
Show

# Scene 1: one question, one answer, across three files.
Sleep 500ms
Type "# How does an MCP request reach the git code?"
Enter
Sleep 700ms
Type "cairn trace run_mcp_server collect_git_diff --snippets"
Sleep 400ms
Enter
Sleep 7s

Hide
Type "clear"
Enter
Sleep 300ms
Show

# Scene 2: an edit in git.rs breaks query.rs, before any build or commit.
Type "# I rename a function. Who still calls the old name?"
Enter
Sleep 700ms
Type "sed -i.bak 's/fn read_git_file_at_rev/fn read_blob/' src/git.rs"
Enter
Sleep 700ms
Type "cairn impact --diff --depth 1"
Sleep 400ms
Enter
Sleep 7s
