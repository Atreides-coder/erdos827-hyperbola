module

public import Init.Classical

@[expose] public section

/-! Grouped original and learned clauses reachable from the final contradiction. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

def C1 (P : Nat → Prop) : Prop := P 0 → ¬ P 1 → False
def C2 (P : Nat → Prop) : Prop := P 1 → ¬ P 4 → False
def C3 (P : Nat → Prop) : Prop := P 1 → ¬ P 2 → False
def C4 (P : Nat → Prop) : Prop := P 2 → ¬ P 5 → False
def C5 (P : Nat → Prop) : Prop := P 2 → ¬ P 3 → False
def C6 (P : Nat → Prop) : Prop := P 3 → ¬ P 6 → False
def C7 (P : Nat → Prop) : Prop := P 4 → ¬ P 10 → False
def C8 (P : Nat → Prop) : Prop := P 4 → ¬ P 5 → False
def C9 (P : Nat → Prop) : Prop := P 5 → ¬ P 11 → False
def C10 (P : Nat → Prop) : Prop := P 5 → ¬ P 7 → False
def C11 (P : Nat → Prop) : Prop := P 5 → ¬ P 6 → False
def C12 (P : Nat → Prop) : Prop := P 6 → ¬ P 12 → False
def C13 (P : Nat → Prop) : Prop := P 6 → ¬ P 8 → False
def C14 (P : Nat → Prop) : Prop := P 7 → ¬ P 13 → False
def C15 (P : Nat → Prop) : Prop := P 7 → ¬ P 8 → False
def C16 (P : Nat → Prop) : Prop := P 8 → ¬ P 14 → False
def C17 (P : Nat → Prop) : Prop := P 8 → ¬ P 9 → False
def C18 (P : Nat → Prop) : Prop := P 9 → ¬ P 15 → False
def C19 (P : Nat → Prop) : Prop := P 10 → ¬ P 20 → False
def C20 (P : Nat → Prop) : Prop := P 10 → ¬ P 11 → False
def C21 (P : Nat → Prop) : Prop := P 11 → ¬ P 21 → False
def C22 (P : Nat → Prop) : Prop := P 11 → ¬ P 13 → False
def C23 (P : Nat → Prop) : Prop := P 11 → ¬ P 12 → False
def C24 (P : Nat → Prop) : Prop := P 12 → ¬ P 22 → False
def C25 (P : Nat → Prop) : Prop := P 12 → ¬ P 14 → False
def C26 (P : Nat → Prop) : Prop := P 13 → ¬ P 23 → False
def C27 (P : Nat → Prop) : Prop := P 13 → ¬ P 16 → False
def C28 (P : Nat → Prop) : Prop := P 13 → ¬ P 14 → False
def C29 (P : Nat → Prop) : Prop := P 14 → ¬ P 24 → False
def C30 (P : Nat → Prop) : Prop := P 14 → ¬ P 17 → False
def C31 (P : Nat → Prop) : Prop := P 14 → ¬ P 15 → False
def C32 (P : Nat → Prop) : Prop := P 15 → ¬ P 25 → False
def C33 (P : Nat → Prop) : Prop := P 15 → ¬ P 18 → False
def C34 (P : Nat → Prop) : Prop := P 16 → ¬ P 26 → False
def C35 (P : Nat → Prop) : Prop := P 16 → ¬ P 17 → False
def C36 (P : Nat → Prop) : Prop := P 17 → ¬ P 27 → False
def C37 (P : Nat → Prop) : Prop := P 17 → ¬ P 18 → False
def C38 (P : Nat → Prop) : Prop := P 18 → ¬ P 28 → False
def C39 (P : Nat → Prop) : Prop := P 18 → ¬ P 19 → False
def C40 (P : Nat → Prop) : Prop := P 19 → ¬ P 29 → False
def C41 (P : Nat → Prop) : Prop := P 20 → ¬ P 21 → False
def C42 (P : Nat → Prop) : Prop := P 21 → ¬ P 23 → False
def C43 (P : Nat → Prop) : Prop := P 21 → ¬ P 22 → False
def C44 (P : Nat → Prop) : Prop := P 22 → ¬ P 24 → False
def C45 (P : Nat → Prop) : Prop := P 23 → ¬ P 26 → False
def C46 (P : Nat → Prop) : Prop := P 23 → ¬ P 24 → False
def C47 (P : Nat → Prop) : Prop := P 24 → ¬ P 27 → False
def C48 (P : Nat → Prop) : Prop := P 24 → ¬ P 25 → False
def C49 (P : Nat → Prop) : Prop := P 25 → ¬ P 28 → False
def C50 (P : Nat → Prop) : Prop := P 26 → ¬ P 30 → False
def C51 (P : Nat → Prop) : Prop := P 26 → ¬ P 27 → False
def C52 (P : Nat → Prop) : Prop := P 27 → ¬ P 31 → False
def C53 (P : Nat → Prop) : Prop := P 27 → ¬ P 28 → False
def C54 (P : Nat → Prop) : Prop := P 28 → ¬ P 32 → False
def C55 (P : Nat → Prop) : Prop := P 28 → ¬ P 29 → False
def C56 (P : Nat → Prop) : Prop := P 29 → ¬ P 33 → False
def C57 (P : Nat → Prop) : Prop := P 30 → ¬ P 31 → False
def C58 (P : Nat → Prop) : Prop := P 31 → ¬ P 32 → False
def C59 (P : Nat → Prop) : Prop := P 32 → ¬ P 33 → False
def C60 (P : Nat → Prop) : Prop := P 33 → ¬ P 34 → False
def C61 (P : Nat → Prop) : Prop := ¬ P 35 → ¬ P 36 → ¬ P 37 → ¬ P 38 → ¬ P 39 → ¬ P 40 → ¬ P 41 → ¬ P 42 → ¬ P 43 → ¬ P 44 → ¬ P 45 → ¬ P 46 → ¬ P 47 → ¬ P 48 → ¬ P 49 → ¬ P 50 → ¬ P 51 → ¬ P 52 → ¬ P 53 → ¬ P 54 → False
def C64 (P : Nat → Prop) : Prop := P 36 → P 0 → P 1 → P 4 → P 10 → P 20 → False
def C66 (P : Nat → Prop) : Prop := P 37 → ¬ P 0 → ¬ P 1 → ¬ P 4 → ¬ P 10 → ¬ P 20 → False
def C67 (P : Nat → Prop) : Prop := P 38 → P 0 → P 1 → P 4 → P 10 → P 20 → False
def C70 (P : Nat → Prop) : Prop := P 40 → P 0 → P 1 → P 4 → P 10 → P 20 → False
def C72 (P : Nat → Prop) : Prop := P 41 → ¬ P 0 → ¬ P 1 → ¬ P 4 → ¬ P 10 → ¬ P 20 → False
def C73 (P : Nat → Prop) : Prop := P 42 → P 0 → P 1 → P 4 → P 10 → P 20 → False
def C76 (P : Nat → Prop) : Prop := P 44 → P 0 → P 1 → P 4 → P 10 → P 20 → False
def C78 (P : Nat → Prop) : Prop := P 45 → ¬ P 0 → ¬ P 1 → ¬ P 4 → ¬ P 10 → ¬ P 20 → False
def C79 (P : Nat → Prop) : Prop := P 46 → P 0 → P 1 → P 4 → P 10 → P 20 → False
def C82 (P : Nat → Prop) : Prop := P 48 → P 0 → P 1 → P 4 → P 10 → P 20 → False
def C84 (P : Nat → Prop) : Prop := P 49 → ¬ P 0 → ¬ P 1 → ¬ P 4 → ¬ P 10 → ¬ P 20 → False
def C85 (P : Nat → Prop) : Prop := P 50 → P 0 → P 1 → P 4 → P 10 → P 20 → False
def C90 (P : Nat → Prop) : Prop := P 53 → ¬ P 0 → ¬ P 1 → ¬ P 4 → ¬ P 10 → ¬ P 20 → False
def C91 (P : Nat → Prop) : Prop := P 54 → P 0 → P 1 → P 4 → P 10 → P 20 → False
def C92 (P : Nat → Prop) : Prop := ¬ P 55 → ¬ P 56 → ¬ P 57 → ¬ P 58 → ¬ P 59 → ¬ P 60 → ¬ P 61 → ¬ P 62 → ¬ P 63 → ¬ P 64 → ¬ P 65 → ¬ P 66 → ¬ P 67 → ¬ P 68 → ¬ P 69 → ¬ P 70 → ¬ P 71 → ¬ P 72 → ¬ P 73 → ¬ P 74 → False
def C95 (P : Nat → Prop) : Prop := P 56 → P 0 → P 2 → P 5 → P 11 → P 21 → False
def C97 (P : Nat → Prop) : Prop := P 57 → ¬ P 0 → ¬ P 2 → ¬ P 5 → ¬ P 11 → ¬ P 21 → False
def C98 (P : Nat → Prop) : Prop := P 58 → P 0 → P 2 → P 5 → P 11 → P 21 → False
def C101 (P : Nat → Prop) : Prop := P 60 → P 0 → P 2 → P 5 → P 11 → P 21 → False
def C103 (P : Nat → Prop) : Prop := P 61 → ¬ P 0 → ¬ P 2 → ¬ P 5 → ¬ P 11 → ¬ P 21 → False
def C104 (P : Nat → Prop) : Prop := P 62 → P 0 → P 2 → P 5 → P 11 → P 21 → False
def C107 (P : Nat → Prop) : Prop := P 64 → P 0 → P 2 → P 5 → P 11 → P 21 → False
def C108 (P : Nat → Prop) : Prop := P 64 → ¬ P 0 → ¬ P 2 → ¬ P 5 → ¬ P 11 → ¬ P 21 → False
def C109 (P : Nat → Prop) : Prop := P 65 → ¬ P 0 → ¬ P 2 → ¬ P 5 → ¬ P 11 → ¬ P 21 → False
def C110 (P : Nat → Prop) : Prop := P 66 → P 0 → P 2 → P 5 → P 11 → P 21 → False
def C113 (P : Nat → Prop) : Prop := P 68 → P 0 → P 2 → P 5 → P 11 → P 21 → False
def C115 (P : Nat → Prop) : Prop := P 69 → ¬ P 0 → ¬ P 2 → ¬ P 5 → ¬ P 11 → ¬ P 21 → False
def C116 (P : Nat → Prop) : Prop := P 70 → P 0 → P 2 → P 5 → P 11 → P 21 → False
def C118 (P : Nat → Prop) : Prop := P 71 → ¬ P 0 → ¬ P 2 → ¬ P 5 → ¬ P 11 → ¬ P 21 → False
def C121 (P : Nat → Prop) : Prop := P 73 → ¬ P 0 → ¬ P 2 → ¬ P 5 → ¬ P 11 → ¬ P 21 → False
def C122 (P : Nat → Prop) : Prop := P 74 → P 0 → P 2 → P 5 → P 11 → P 21 → False
def C123 (P : Nat → Prop) : Prop := ¬ P 75 → ¬ P 76 → ¬ P 77 → ¬ P 78 → ¬ P 79 → ¬ P 80 → ¬ P 81 → ¬ P 82 → ¬ P 83 → ¬ P 84 → ¬ P 85 → ¬ P 86 → ¬ P 87 → ¬ P 88 → ¬ P 89 → ¬ P 90 → ¬ P 91 → ¬ P 92 → ¬ P 93 → ¬ P 94 → False
def C126 (P : Nat → Prop) : Prop := P 76 → P 0 → P 3 → P 6 → P 12 → P 22 → False
def C128 (P : Nat → Prop) : Prop := P 77 → ¬ P 0 → ¬ P 3 → ¬ P 6 → ¬ P 12 → ¬ P 22 → False
def C129 (P : Nat → Prop) : Prop := P 78 → P 0 → P 3 → P 6 → P 12 → P 22 → False
def C132 (P : Nat → Prop) : Prop := P 80 → P 0 → P 3 → P 6 → P 12 → P 22 → False
def C134 (P : Nat → Prop) : Prop := P 81 → ¬ P 0 → ¬ P 3 → ¬ P 6 → ¬ P 12 → ¬ P 22 → False
def C135 (P : Nat → Prop) : Prop := P 82 → P 0 → P 3 → P 6 → P 12 → P 22 → False
def C138 (P : Nat → Prop) : Prop := P 84 → P 0 → P 3 → P 6 → P 12 → P 22 → False
def C140 (P : Nat → Prop) : Prop := P 85 → ¬ P 0 → ¬ P 3 → ¬ P 6 → ¬ P 12 → ¬ P 22 → False
def C141 (P : Nat → Prop) : Prop := P 86 → P 0 → P 3 → P 6 → P 12 → P 22 → False
def C144 (P : Nat → Prop) : Prop := P 88 → P 0 → P 3 → P 6 → P 12 → P 22 → False
def C146 (P : Nat → Prop) : Prop := P 89 → ¬ P 0 → ¬ P 3 → ¬ P 6 → ¬ P 12 → ¬ P 22 → False
def C147 (P : Nat → Prop) : Prop := P 90 → P 0 → P 3 → P 6 → P 12 → P 22 → False
def C152 (P : Nat → Prop) : Prop := P 93 → ¬ P 0 → ¬ P 3 → ¬ P 6 → ¬ P 12 → ¬ P 22 → False
def C153 (P : Nat → Prop) : Prop := P 94 → P 0 → P 3 → P 6 → P 12 → P 22 → False
def C154 (P : Nat → Prop) : Prop := ¬ P 95 → ¬ P 96 → ¬ P 97 → ¬ P 98 → ¬ P 99 → ¬ P 100 → ¬ P 101 → ¬ P 102 → ¬ P 103 → ¬ P 104 → ¬ P 105 → ¬ P 106 → ¬ P 107 → ¬ P 108 → ¬ P 109 → ¬ P 110 → ¬ P 111 → ¬ P 112 → ¬ P 113 → ¬ P 114 → False
def C155 (P : Nat → Prop) : Prop := P 95 → P 1 → P 2 → P 7 → P 13 → P 23 → False
def C156 (P : Nat → Prop) : Prop := P 95 → ¬ P 1 → ¬ P 2 → ¬ P 7 → ¬ P 13 → ¬ P 23 → False
def C157 (P : Nat → Prop) : Prop := P 96 → P 1 → P 2 → P 7 → P 13 → P 23 → False
def C159 (P : Nat → Prop) : Prop := P 97 → ¬ P 1 → ¬ P 2 → ¬ P 7 → ¬ P 13 → ¬ P 23 → False
def C160 (P : Nat → Prop) : Prop := P 98 → P 1 → P 2 → P 7 → P 13 → P 23 → False
def C161 (P : Nat → Prop) : Prop := P 99 → P 1 → P 2 → P 7 → P 13 → P 23 → False
def C162 (P : Nat → Prop) : Prop := P 99 → ¬ P 1 → ¬ P 2 → ¬ P 7 → ¬ P 13 → ¬ P 23 → False
def C163 (P : Nat → Prop) : Prop := P 100 → P 1 → P 2 → P 7 → P 13 → P 23 → False
def C165 (P : Nat → Prop) : Prop := P 101 → ¬ P 1 → ¬ P 2 → ¬ P 7 → ¬ P 13 → ¬ P 23 → False
def C166 (P : Nat → Prop) : Prop := P 102 → P 1 → P 2 → P 7 → P 13 → P 23 → False
def C167 (P : Nat → Prop) : Prop := P 103 → P 1 → P 2 → P 7 → P 13 → P 23 → False
def C169 (P : Nat → Prop) : Prop := P 104 → P 1 → P 2 → P 7 → P 13 → P 23 → False
def C170 (P : Nat → Prop) : Prop := P 104 → ¬ P 1 → ¬ P 2 → ¬ P 7 → ¬ P 13 → ¬ P 23 → False
def C171 (P : Nat → Prop) : Prop := P 105 → ¬ P 1 → ¬ P 2 → ¬ P 7 → ¬ P 13 → ¬ P 23 → False
def C172 (P : Nat → Prop) : Prop := P 106 → P 1 → P 2 → P 7 → P 13 → P 23 → False
def C173 (P : Nat → Prop) : Prop := P 107 → P 1 → P 2 → P 7 → P 13 → P 23 → False
def C175 (P : Nat → Prop) : Prop := P 108 → P 1 → P 2 → P 7 → P 13 → P 23 → False
def C177 (P : Nat → Prop) : Prop := P 109 → ¬ P 1 → ¬ P 2 → ¬ P 7 → ¬ P 13 → ¬ P 23 → False
def C178 (P : Nat → Prop) : Prop := P 110 → P 1 → P 2 → P 7 → P 13 → P 23 → False
def C179 (P : Nat → Prop) : Prop := P 111 → P 1 → P 2 → P 7 → P 13 → P 23 → False
def C180 (P : Nat → Prop) : Prop := P 111 → ¬ P 1 → ¬ P 2 → ¬ P 7 → ¬ P 13 → ¬ P 23 → False
def C181 (P : Nat → Prop) : Prop := P 112 → P 1 → P 2 → P 7 → P 13 → P 23 → False
def C183 (P : Nat → Prop) : Prop := P 113 → ¬ P 1 → ¬ P 2 → ¬ P 7 → ¬ P 13 → ¬ P 23 → False
def C184 (P : Nat → Prop) : Prop := P 114 → P 1 → P 2 → P 7 → P 13 → P 23 → False
def C185 (P : Nat → Prop) : Prop := ¬ P 115 → ¬ P 116 → ¬ P 117 → ¬ P 118 → ¬ P 119 → ¬ P 120 → ¬ P 121 → ¬ P 122 → ¬ P 123 → ¬ P 124 → ¬ P 125 → ¬ P 126 → ¬ P 127 → ¬ P 128 → ¬ P 129 → ¬ P 130 → ¬ P 131 → ¬ P 132 → ¬ P 133 → ¬ P 134 → False
def C188 (P : Nat → Prop) : Prop := P 116 → P 1 → P 3 → P 8 → P 14 → P 24 → False
def C190 (P : Nat → Prop) : Prop := P 117 → ¬ P 1 → ¬ P 3 → ¬ P 8 → ¬ P 14 → ¬ P 24 → False
def C191 (P : Nat → Prop) : Prop := P 118 → P 1 → P 3 → P 8 → P 14 → P 24 → False
def C194 (P : Nat → Prop) : Prop := P 120 → P 1 → P 3 → P 8 → P 14 → P 24 → False
def C196 (P : Nat → Prop) : Prop := P 121 → ¬ P 1 → ¬ P 3 → ¬ P 8 → ¬ P 14 → ¬ P 24 → False
def C197 (P : Nat → Prop) : Prop := P 122 → P 1 → P 3 → P 8 → P 14 → P 24 → False
def C200 (P : Nat → Prop) : Prop := P 124 → P 1 → P 3 → P 8 → P 14 → P 24 → False
def C202 (P : Nat → Prop) : Prop := P 125 → ¬ P 1 → ¬ P 3 → ¬ P 8 → ¬ P 14 → ¬ P 24 → False
def C203 (P : Nat → Prop) : Prop := P 126 → P 1 → P 3 → P 8 → P 14 → P 24 → False
def C206 (P : Nat → Prop) : Prop := P 128 → P 1 → P 3 → P 8 → P 14 → P 24 → False
def C208 (P : Nat → Prop) : Prop := P 129 → ¬ P 1 → ¬ P 3 → ¬ P 8 → ¬ P 14 → ¬ P 24 → False
def C209 (P : Nat → Prop) : Prop := P 130 → P 1 → P 3 → P 8 → P 14 → P 24 → False
def C214 (P : Nat → Prop) : Prop := P 133 → ¬ P 1 → ¬ P 3 → ¬ P 8 → ¬ P 14 → ¬ P 24 → False
def C215 (P : Nat → Prop) : Prop := P 134 → P 1 → P 3 → P 8 → P 14 → P 24 → False
def C216 (P : Nat → Prop) : Prop := ¬ P 135 → ¬ P 136 → ¬ P 137 → ¬ P 138 → ¬ P 139 → ¬ P 140 → ¬ P 141 → ¬ P 142 → ¬ P 143 → ¬ P 144 → ¬ P 145 → ¬ P 146 → ¬ P 147 → ¬ P 148 → ¬ P 149 → ¬ P 150 → ¬ P 151 → ¬ P 152 → ¬ P 153 → ¬ P 154 → False
def C217 (P : Nat → Prop) : Prop := P 135 → P 2 → P 3 → P 9 → P 15 → P 25 → False
def C218 (P : Nat → Prop) : Prop := P 135 → ¬ P 2 → ¬ P 3 → ¬ P 9 → ¬ P 15 → ¬ P 25 → False
def C219 (P : Nat → Prop) : Prop := P 136 → P 2 → P 3 → P 9 → P 15 → P 25 → False
def C221 (P : Nat → Prop) : Prop := P 137 → ¬ P 2 → ¬ P 3 → ¬ P 9 → ¬ P 15 → ¬ P 25 → False
def C222 (P : Nat → Prop) : Prop := P 138 → P 2 → P 3 → P 9 → P 15 → P 25 → False
def C223 (P : Nat → Prop) : Prop := P 139 → P 2 → P 3 → P 9 → P 15 → P 25 → False
def C224 (P : Nat → Prop) : Prop := P 139 → ¬ P 2 → ¬ P 3 → ¬ P 9 → ¬ P 15 → ¬ P 25 → False
def C225 (P : Nat → Prop) : Prop := P 140 → P 2 → P 3 → P 9 → P 15 → P 25 → False
def C227 (P : Nat → Prop) : Prop := P 141 → ¬ P 2 → ¬ P 3 → ¬ P 9 → ¬ P 15 → ¬ P 25 → False
def C228 (P : Nat → Prop) : Prop := P 142 → P 2 → P 3 → P 9 → P 15 → P 25 → False
def C229 (P : Nat → Prop) : Prop := P 143 → P 2 → P 3 → P 9 → P 15 → P 25 → False
def C231 (P : Nat → Prop) : Prop := P 144 → P 2 → P 3 → P 9 → P 15 → P 25 → False
def C233 (P : Nat → Prop) : Prop := P 145 → ¬ P 2 → ¬ P 3 → ¬ P 9 → ¬ P 15 → ¬ P 25 → False
def C234 (P : Nat → Prop) : Prop := P 146 → P 2 → P 3 → P 9 → P 15 → P 25 → False
def C237 (P : Nat → Prop) : Prop := P 148 → P 2 → P 3 → P 9 → P 15 → P 25 → False
def C239 (P : Nat → Prop) : Prop := P 149 → ¬ P 2 → ¬ P 3 → ¬ P 9 → ¬ P 15 → ¬ P 25 → False
def C240 (P : Nat → Prop) : Prop := P 150 → P 2 → P 3 → P 9 → P 15 → P 25 → False
def C243 (P : Nat → Prop) : Prop := P 152 → P 2 → P 3 → P 9 → P 15 → P 25 → False
def C245 (P : Nat → Prop) : Prop := P 153 → ¬ P 2 → ¬ P 3 → ¬ P 9 → ¬ P 15 → ¬ P 25 → False
def C246 (P : Nat → Prop) : Prop := P 154 → P 2 → P 3 → P 9 → P 15 → P 25 → False
def C247 (P : Nat → Prop) : Prop := ¬ P 155 → ¬ P 156 → ¬ P 157 → ¬ P 158 → ¬ P 159 → ¬ P 160 → ¬ P 161 → ¬ P 162 → ¬ P 163 → ¬ P 164 → ¬ P 165 → ¬ P 166 → ¬ P 167 → ¬ P 168 → ¬ P 169 → ¬ P 170 → ¬ P 171 → ¬ P 172 → ¬ P 173 → ¬ P 174 → False
def C250 (P : Nat → Prop) : Prop := P 156 → P 4 → P 5 → P 7 → P 16 → P 26 → False
def C252 (P : Nat → Prop) : Prop := P 157 → ¬ P 4 → ¬ P 5 → ¬ P 7 → ¬ P 16 → ¬ P 26 → False
def C253 (P : Nat → Prop) : Prop := P 158 → P 4 → P 5 → P 7 → P 16 → P 26 → False
def C256 (P : Nat → Prop) : Prop := P 160 → P 4 → P 5 → P 7 → P 16 → P 26 → False
def C258 (P : Nat → Prop) : Prop := P 161 → ¬ P 4 → ¬ P 5 → ¬ P 7 → ¬ P 16 → ¬ P 26 → False
def C259 (P : Nat → Prop) : Prop := P 162 → P 4 → P 5 → P 7 → P 16 → P 26 → False
def C262 (P : Nat → Prop) : Prop := P 164 → P 4 → P 5 → P 7 → P 16 → P 26 → False
def C264 (P : Nat → Prop) : Prop := P 165 → ¬ P 4 → ¬ P 5 → ¬ P 7 → ¬ P 16 → ¬ P 26 → False
def C265 (P : Nat → Prop) : Prop := P 166 → P 4 → P 5 → P 7 → P 16 → P 26 → False
def C268 (P : Nat → Prop) : Prop := P 168 → P 4 → P 5 → P 7 → P 16 → P 26 → False
def C270 (P : Nat → Prop) : Prop := P 169 → ¬ P 4 → ¬ P 5 → ¬ P 7 → ¬ P 16 → ¬ P 26 → False
def C271 (P : Nat → Prop) : Prop := P 170 → P 4 → P 5 → P 7 → P 16 → P 26 → False
def C274 (P : Nat → Prop) : Prop := P 172 → P 4 → P 5 → P 7 → P 16 → P 26 → False
def C276 (P : Nat → Prop) : Prop := P 173 → ¬ P 4 → ¬ P 5 → ¬ P 7 → ¬ P 16 → ¬ P 26 → False
def C277 (P : Nat → Prop) : Prop := P 174 → P 4 → P 5 → P 7 → P 16 → P 26 → False
def C278 (P : Nat → Prop) : Prop := ¬ P 175 → ¬ P 176 → ¬ P 177 → ¬ P 178 → ¬ P 179 → ¬ P 180 → ¬ P 181 → ¬ P 182 → ¬ P 183 → ¬ P 184 → ¬ P 185 → ¬ P 186 → ¬ P 187 → ¬ P 188 → ¬ P 189 → ¬ P 190 → ¬ P 191 → ¬ P 192 → ¬ P 193 → ¬ P 194 → False
def C281 (P : Nat → Prop) : Prop := P 176 → P 4 → P 6 → P 8 → P 17 → P 27 → False
def C283 (P : Nat → Prop) : Prop := P 177 → ¬ P 4 → ¬ P 6 → ¬ P 8 → ¬ P 17 → ¬ P 27 → False
def C284 (P : Nat → Prop) : Prop := P 178 → P 4 → P 6 → P 8 → P 17 → P 27 → False
def C287 (P : Nat → Prop) : Prop := P 180 → P 4 → P 6 → P 8 → P 17 → P 27 → False
def C289 (P : Nat → Prop) : Prop := P 181 → ¬ P 4 → ¬ P 6 → ¬ P 8 → ¬ P 17 → ¬ P 27 → False
def C290 (P : Nat → Prop) : Prop := P 182 → P 4 → P 6 → P 8 → P 17 → P 27 → False
def C293 (P : Nat → Prop) : Prop := P 184 → P 4 → P 6 → P 8 → P 17 → P 27 → False
def C295 (P : Nat → Prop) : Prop := P 185 → ¬ P 4 → ¬ P 6 → ¬ P 8 → ¬ P 17 → ¬ P 27 → False
def C296 (P : Nat → Prop) : Prop := P 186 → P 4 → P 6 → P 8 → P 17 → P 27 → False
def C297 (P : Nat → Prop) : Prop := P 187 → P 4 → P 6 → P 8 → P 17 → P 27 → False
def C299 (P : Nat → Prop) : Prop := P 188 → P 4 → P 6 → P 8 → P 17 → P 27 → False
def C301 (P : Nat → Prop) : Prop := P 189 → ¬ P 4 → ¬ P 6 → ¬ P 8 → ¬ P 17 → ¬ P 27 → False
def C302 (P : Nat → Prop) : Prop := P 190 → P 4 → P 6 → P 8 → P 17 → P 27 → False
def C305 (P : Nat → Prop) : Prop := P 192 → P 4 → P 6 → P 8 → P 17 → P 27 → False
def C307 (P : Nat → Prop) : Prop := P 193 → ¬ P 4 → ¬ P 6 → ¬ P 8 → ¬ P 17 → ¬ P 27 → False
def C308 (P : Nat → Prop) : Prop := P 194 → P 4 → P 6 → P 8 → P 17 → P 27 → False
def C309 (P : Nat → Prop) : Prop := ¬ P 195 → ¬ P 196 → ¬ P 197 → ¬ P 198 → ¬ P 199 → ¬ P 200 → ¬ P 201 → ¬ P 202 → ¬ P 203 → ¬ P 204 → ¬ P 205 → ¬ P 206 → ¬ P 207 → ¬ P 208 → ¬ P 209 → ¬ P 210 → ¬ P 211 → ¬ P 212 → ¬ P 213 → ¬ P 214 → False
def C310 (P : Nat → Prop) : Prop := P 195 → P 5 → P 6 → P 9 → P 18 → P 28 → False
def C312 (P : Nat → Prop) : Prop := P 196 → P 5 → P 6 → P 9 → P 18 → P 28 → False
def C314 (P : Nat → Prop) : Prop := P 197 → ¬ P 5 → ¬ P 6 → ¬ P 9 → ¬ P 18 → ¬ P 28 → False
def C315 (P : Nat → Prop) : Prop := P 198 → P 5 → P 6 → P 9 → P 18 → P 28 → False
def C316 (P : Nat → Prop) : Prop := P 199 → P 5 → P 6 → P 9 → P 18 → P 28 → False
def C318 (P : Nat → Prop) : Prop := P 200 → P 5 → P 6 → P 9 → P 18 → P 28 → False
def C320 (P : Nat → Prop) : Prop := P 201 → ¬ P 5 → ¬ P 6 → ¬ P 9 → ¬ P 18 → ¬ P 28 → False
def C321 (P : Nat → Prop) : Prop := P 202 → P 5 → P 6 → P 9 → P 18 → P 28 → False
def C324 (P : Nat → Prop) : Prop := P 204 → P 5 → P 6 → P 9 → P 18 → P 28 → False
def C326 (P : Nat → Prop) : Prop := P 205 → ¬ P 5 → ¬ P 6 → ¬ P 9 → ¬ P 18 → ¬ P 28 → False
def C327 (P : Nat → Prop) : Prop := P 206 → P 5 → P 6 → P 9 → P 18 → P 28 → False
def C330 (P : Nat → Prop) : Prop := P 208 → P 5 → P 6 → P 9 → P 18 → P 28 → False
def C332 (P : Nat → Prop) : Prop := P 209 → ¬ P 5 → ¬ P 6 → ¬ P 9 → ¬ P 18 → ¬ P 28 → False
def C333 (P : Nat → Prop) : Prop := P 210 → P 5 → P 6 → P 9 → P 18 → P 28 → False
def C338 (P : Nat → Prop) : Prop := P 213 → ¬ P 5 → ¬ P 6 → ¬ P 9 → ¬ P 18 → ¬ P 28 → False
def C339 (P : Nat → Prop) : Prop := P 214 → P 5 → P 6 → P 9 → P 18 → P 28 → False
def C340 (P : Nat → Prop) : Prop := ¬ P 215 → ¬ P 216 → ¬ P 217 → ¬ P 218 → ¬ P 219 → ¬ P 220 → ¬ P 221 → ¬ P 222 → ¬ P 223 → ¬ P 224 → ¬ P 225 → ¬ P 226 → ¬ P 227 → ¬ P 228 → ¬ P 229 → ¬ P 230 → ¬ P 231 → ¬ P 232 → ¬ P 233 → ¬ P 234 → False
def C343 (P : Nat → Prop) : Prop := P 216 → P 7 → P 8 → P 9 → P 19 → P 29 → False
def C346 (P : Nat → Prop) : Prop := P 218 → P 7 → P 8 → P 9 → P 19 → P 29 → False
def C349 (P : Nat → Prop) : Prop := P 220 → P 7 → P 8 → P 9 → P 19 → P 29 → False
def C352 (P : Nat → Prop) : Prop := P 222 → P 7 → P 8 → P 9 → P 19 → P 29 → False
def C355 (P : Nat → Prop) : Prop := P 224 → P 7 → P 8 → P 9 → P 19 → P 29 → False
def C358 (P : Nat → Prop) : Prop := P 226 → P 7 → P 8 → P 9 → P 19 → P 29 → False
def C361 (P : Nat → Prop) : Prop := P 228 → P 7 → P 8 → P 9 → P 19 → P 29 → False
def C364 (P : Nat → Prop) : Prop := P 230 → P 7 → P 8 → P 9 → P 19 → P 29 → False
def C370 (P : Nat → Prop) : Prop := P 234 → P 7 → P 8 → P 9 → P 19 → P 29 → False
def C371 (P : Nat → Prop) : Prop := ¬ P 235 → ¬ P 236 → ¬ P 237 → ¬ P 238 → ¬ P 239 → ¬ P 240 → ¬ P 241 → ¬ P 242 → ¬ P 243 → ¬ P 244 → ¬ P 245 → ¬ P 246 → ¬ P 247 → ¬ P 248 → ¬ P 249 → ¬ P 250 → ¬ P 251 → ¬ P 252 → ¬ P 253 → ¬ P 254 → False
def C374 (P : Nat → Prop) : Prop := P 236 → P 10 → P 11 → P 13 → P 16 → P 30 → False
def C376 (P : Nat → Prop) : Prop := P 237 → ¬ P 10 → ¬ P 11 → ¬ P 13 → ¬ P 16 → ¬ P 30 → False
def C377 (P : Nat → Prop) : Prop := P 238 → P 10 → P 11 → P 13 → P 16 → P 30 → False
def C380 (P : Nat → Prop) : Prop := P 240 → P 10 → P 11 → P 13 → P 16 → P 30 → False
def C382 (P : Nat → Prop) : Prop := P 241 → ¬ P 10 → ¬ P 11 → ¬ P 13 → ¬ P 16 → ¬ P 30 → False
def C383 (P : Nat → Prop) : Prop := P 242 → P 10 → P 11 → P 13 → P 16 → P 30 → False
def C386 (P : Nat → Prop) : Prop := P 244 → P 10 → P 11 → P 13 → P 16 → P 30 → False
def C388 (P : Nat → Prop) : Prop := P 245 → ¬ P 10 → ¬ P 11 → ¬ P 13 → ¬ P 16 → ¬ P 30 → False
def C389 (P : Nat → Prop) : Prop := P 246 → P 10 → P 11 → P 13 → P 16 → P 30 → False
def C392 (P : Nat → Prop) : Prop := P 248 → P 10 → P 11 → P 13 → P 16 → P 30 → False
def C394 (P : Nat → Prop) : Prop := P 249 → ¬ P 10 → ¬ P 11 → ¬ P 13 → ¬ P 16 → ¬ P 30 → False
def C395 (P : Nat → Prop) : Prop := P 250 → P 10 → P 11 → P 13 → P 16 → P 30 → False
def C400 (P : Nat → Prop) : Prop := P 253 → ¬ P 10 → ¬ P 11 → ¬ P 13 → ¬ P 16 → ¬ P 30 → False
def C401 (P : Nat → Prop) : Prop := P 254 → P 10 → P 11 → P 13 → P 16 → P 30 → False
def C402 (P : Nat → Prop) : Prop := ¬ P 255 → ¬ P 256 → ¬ P 257 → ¬ P 258 → ¬ P 259 → ¬ P 260 → ¬ P 261 → ¬ P 262 → ¬ P 263 → ¬ P 264 → ¬ P 265 → ¬ P 266 → ¬ P 267 → ¬ P 268 → ¬ P 269 → ¬ P 270 → ¬ P 271 → ¬ P 272 → ¬ P 273 → ¬ P 274 → False
def C405 (P : Nat → Prop) : Prop := P 256 → P 10 → P 12 → P 14 → P 17 → P 31 → False
def C407 (P : Nat → Prop) : Prop := P 257 → ¬ P 10 → ¬ P 12 → ¬ P 14 → ¬ P 17 → ¬ P 31 → False
def C408 (P : Nat → Prop) : Prop := P 258 → P 10 → P 12 → P 14 → P 17 → P 31 → False
def C411 (P : Nat → Prop) : Prop := P 260 → P 10 → P 12 → P 14 → P 17 → P 31 → False
def C413 (P : Nat → Prop) : Prop := P 261 → ¬ P 10 → ¬ P 12 → ¬ P 14 → ¬ P 17 → ¬ P 31 → False
def C414 (P : Nat → Prop) : Prop := P 262 → P 10 → P 12 → P 14 → P 17 → P 31 → False
def C417 (P : Nat → Prop) : Prop := P 264 → P 10 → P 12 → P 14 → P 17 → P 31 → False
def C419 (P : Nat → Prop) : Prop := P 265 → ¬ P 10 → ¬ P 12 → ¬ P 14 → ¬ P 17 → ¬ P 31 → False
def C420 (P : Nat → Prop) : Prop := P 266 → P 10 → P 12 → P 14 → P 17 → P 31 → False
def C423 (P : Nat → Prop) : Prop := P 268 → P 10 → P 12 → P 14 → P 17 → P 31 → False
def C425 (P : Nat → Prop) : Prop := P 269 → ¬ P 10 → ¬ P 12 → ¬ P 14 → ¬ P 17 → ¬ P 31 → False
def C426 (P : Nat → Prop) : Prop := P 270 → P 10 → P 12 → P 14 → P 17 → P 31 → False
def C431 (P : Nat → Prop) : Prop := P 273 → ¬ P 10 → ¬ P 12 → ¬ P 14 → ¬ P 17 → ¬ P 31 → False
def C432 (P : Nat → Prop) : Prop := P 274 → P 10 → P 12 → P 14 → P 17 → P 31 → False
def C433 (P : Nat → Prop) : Prop := ¬ P 275 → ¬ P 276 → ¬ P 277 → ¬ P 278 → ¬ P 279 → ¬ P 280 → ¬ P 281 → ¬ P 282 → ¬ P 283 → ¬ P 284 → ¬ P 285 → ¬ P 286 → ¬ P 287 → ¬ P 288 → ¬ P 289 → ¬ P 290 → ¬ P 291 → ¬ P 292 → ¬ P 293 → ¬ P 294 → False
def C434 (P : Nat → Prop) : Prop := P 275 → P 11 → P 12 → P 15 → P 18 → P 32 → False
def C436 (P : Nat → Prop) : Prop := P 276 → P 11 → P 12 → P 15 → P 18 → P 32 → False
def C438 (P : Nat → Prop) : Prop := P 277 → ¬ P 11 → ¬ P 12 → ¬ P 15 → ¬ P 18 → ¬ P 32 → False
def C439 (P : Nat → Prop) : Prop := P 278 → P 11 → P 12 → P 15 → P 18 → P 32 → False
def C440 (P : Nat → Prop) : Prop := P 279 → P 11 → P 12 → P 15 → P 18 → P 32 → False
def C442 (P : Nat → Prop) : Prop := P 280 → P 11 → P 12 → P 15 → P 18 → P 32 → False
def C444 (P : Nat → Prop) : Prop := P 281 → ¬ P 11 → ¬ P 12 → ¬ P 15 → ¬ P 18 → ¬ P 32 → False
def C445 (P : Nat → Prop) : Prop := P 282 → P 11 → P 12 → P 15 → P 18 → P 32 → False
def C448 (P : Nat → Prop) : Prop := P 284 → P 11 → P 12 → P 15 → P 18 → P 32 → False
def C450 (P : Nat → Prop) : Prop := P 285 → ¬ P 11 → ¬ P 12 → ¬ P 15 → ¬ P 18 → ¬ P 32 → False
def C451 (P : Nat → Prop) : Prop := P 286 → P 11 → P 12 → P 15 → P 18 → P 32 → False
def C454 (P : Nat → Prop) : Prop := P 288 → P 11 → P 12 → P 15 → P 18 → P 32 → False
def C456 (P : Nat → Prop) : Prop := P 289 → ¬ P 11 → ¬ P 12 → ¬ P 15 → ¬ P 18 → ¬ P 32 → False
def C457 (P : Nat → Prop) : Prop := P 290 → P 11 → P 12 → P 15 → P 18 → P 32 → False
def C462 (P : Nat → Prop) : Prop := P 293 → ¬ P 11 → ¬ P 12 → ¬ P 15 → ¬ P 18 → ¬ P 32 → False
def C463 (P : Nat → Prop) : Prop := P 294 → P 11 → P 12 → P 15 → P 18 → P 32 → False
def C464 (P : Nat → Prop) : Prop := ¬ P 295 → ¬ P 296 → ¬ P 297 → ¬ P 298 → ¬ P 299 → ¬ P 300 → ¬ P 301 → ¬ P 302 → ¬ P 303 → ¬ P 304 → ¬ P 305 → ¬ P 306 → ¬ P 307 → ¬ P 308 → ¬ P 309 → ¬ P 310 → ¬ P 311 → ¬ P 312 → ¬ P 313 → ¬ P 314 → False
def C465 (P : Nat → Prop) : Prop := P 295 → P 13 → P 14 → P 15 → P 19 → P 33 → False
def C467 (P : Nat → Prop) : Prop := P 296 → P 13 → P 14 → P 15 → P 19 → P 33 → False
def C469 (P : Nat → Prop) : Prop := P 297 → ¬ P 13 → ¬ P 14 → ¬ P 15 → ¬ P 19 → ¬ P 33 → False
def C470 (P : Nat → Prop) : Prop := P 298 → P 13 → P 14 → P 15 → P 19 → P 33 → False
def C471 (P : Nat → Prop) : Prop := P 299 → P 13 → P 14 → P 15 → P 19 → P 33 → False
def C473 (P : Nat → Prop) : Prop := P 300 → P 13 → P 14 → P 15 → P 19 → P 33 → False
def C475 (P : Nat → Prop) : Prop := P 301 → ¬ P 13 → ¬ P 14 → ¬ P 15 → ¬ P 19 → ¬ P 33 → False
def C476 (P : Nat → Prop) : Prop := P 302 → P 13 → P 14 → P 15 → P 19 → P 33 → False
def C479 (P : Nat → Prop) : Prop := P 304 → P 13 → P 14 → P 15 → P 19 → P 33 → False
def C481 (P : Nat → Prop) : Prop := P 305 → ¬ P 13 → ¬ P 14 → ¬ P 15 → ¬ P 19 → ¬ P 33 → False
def C482 (P : Nat → Prop) : Prop := P 306 → P 13 → P 14 → P 15 → P 19 → P 33 → False
def C485 (P : Nat → Prop) : Prop := P 308 → P 13 → P 14 → P 15 → P 19 → P 33 → False
def C487 (P : Nat → Prop) : Prop := P 309 → ¬ P 13 → ¬ P 14 → ¬ P 15 → ¬ P 19 → ¬ P 33 → False
def C488 (P : Nat → Prop) : Prop := P 310 → P 13 → P 14 → P 15 → P 19 → P 33 → False
def C493 (P : Nat → Prop) : Prop := P 313 → ¬ P 13 → ¬ P 14 → ¬ P 15 → ¬ P 19 → ¬ P 33 → False
def C494 (P : Nat → Prop) : Prop := P 314 → P 13 → P 14 → P 15 → P 19 → P 33 → False
def C495 (P : Nat → Prop) : Prop := ¬ P 315 → ¬ P 316 → ¬ P 317 → ¬ P 318 → ¬ P 319 → ¬ P 320 → ¬ P 321 → ¬ P 322 → ¬ P 323 → ¬ P 324 → ¬ P 325 → ¬ P 326 → ¬ P 327 → ¬ P 328 → ¬ P 329 → ¬ P 330 → ¬ P 331 → ¬ P 332 → ¬ P 333 → ¬ P 334 → False
def C496 (P : Nat → Prop) : Prop := P 315 → P 16 → P 17 → P 18 → P 19 → P 34 → False
def C498 (P : Nat → Prop) : Prop := P 316 → P 16 → P 17 → P 18 → P 19 → P 34 → False
def C501 (P : Nat → Prop) : Prop := P 318 → P 16 → P 17 → P 18 → P 19 → P 34 → False
def C502 (P : Nat → Prop) : Prop := P 319 → P 16 → P 17 → P 18 → P 19 → P 34 → False
def C504 (P : Nat → Prop) : Prop := P 320 → P 16 → P 17 → P 18 → P 19 → P 34 → False
def C507 (P : Nat → Prop) : Prop := P 322 → P 16 → P 17 → P 18 → P 19 → P 34 → False
def C508 (P : Nat → Prop) : Prop := P 323 → P 16 → P 17 → P 18 → P 19 → P 34 → False
def C510 (P : Nat → Prop) : Prop := P 324 → P 16 → P 17 → P 18 → P 19 → P 34 → False
def C513 (P : Nat → Prop) : Prop := P 326 → P 16 → P 17 → P 18 → P 19 → P 34 → False
def C516 (P : Nat → Prop) : Prop := P 328 → P 16 → P 17 → P 18 → P 19 → P 34 → False
def C519 (P : Nat → Prop) : Prop := P 330 → P 16 → P 17 → P 18 → P 19 → P 34 → False
def C525 (P : Nat → Prop) : Prop := P 334 → P 16 → P 17 → P 18 → P 19 → P 34 → False
def C526 (P : Nat → Prop) : Prop := ¬ P 335 → ¬ P 336 → ¬ P 337 → ¬ P 338 → ¬ P 339 → ¬ P 340 → ¬ P 341 → ¬ P 342 → ¬ P 343 → ¬ P 344 → ¬ P 345 → ¬ P 346 → ¬ P 347 → ¬ P 348 → ¬ P 349 → ¬ P 350 → ¬ P 351 → ¬ P 352 → ¬ P 353 → ¬ P 354 → False
def C529 (P : Nat → Prop) : Prop := P 336 → P 20 → P 21 → P 23 → P 26 → P 30 → False
def C531 (P : Nat → Prop) : Prop := P 337 → ¬ P 20 → ¬ P 21 → ¬ P 23 → ¬ P 26 → ¬ P 30 → False
def C532 (P : Nat → Prop) : Prop := P 338 → P 20 → P 21 → P 23 → P 26 → P 30 → False
def C535 (P : Nat → Prop) : Prop := P 340 → P 20 → P 21 → P 23 → P 26 → P 30 → False
def C537 (P : Nat → Prop) : Prop := P 341 → ¬ P 20 → ¬ P 21 → ¬ P 23 → ¬ P 26 → ¬ P 30 → False
def C538 (P : Nat → Prop) : Prop := P 342 → P 20 → P 21 → P 23 → P 26 → P 30 → False
def C541 (P : Nat → Prop) : Prop := P 344 → P 20 → P 21 → P 23 → P 26 → P 30 → False
def C543 (P : Nat → Prop) : Prop := P 345 → ¬ P 20 → ¬ P 21 → ¬ P 23 → ¬ P 26 → ¬ P 30 → False
def C544 (P : Nat → Prop) : Prop := P 346 → P 20 → P 21 → P 23 → P 26 → P 30 → False
def C547 (P : Nat → Prop) : Prop := P 348 → P 20 → P 21 → P 23 → P 26 → P 30 → False
def C549 (P : Nat → Prop) : Prop := P 349 → ¬ P 20 → ¬ P 21 → ¬ P 23 → ¬ P 26 → ¬ P 30 → False
def C550 (P : Nat → Prop) : Prop := P 350 → P 20 → P 21 → P 23 → P 26 → P 30 → False
def C555 (P : Nat → Prop) : Prop := P 353 → ¬ P 20 → ¬ P 21 → ¬ P 23 → ¬ P 26 → ¬ P 30 → False
def C556 (P : Nat → Prop) : Prop := P 354 → P 20 → P 21 → P 23 → P 26 → P 30 → False
def C557 (P : Nat → Prop) : Prop := ¬ P 355 → ¬ P 356 → ¬ P 357 → ¬ P 358 → ¬ P 359 → ¬ P 360 → ¬ P 361 → ¬ P 362 → ¬ P 363 → ¬ P 364 → ¬ P 365 → ¬ P 366 → ¬ P 367 → ¬ P 368 → ¬ P 369 → ¬ P 370 → ¬ P 371 → ¬ P 372 → ¬ P 373 → ¬ P 374 → False
def C560 (P : Nat → Prop) : Prop := P 356 → P 20 → P 22 → P 24 → P 27 → P 31 → False
def C562 (P : Nat → Prop) : Prop := P 357 → ¬ P 20 → ¬ P 22 → ¬ P 24 → ¬ P 27 → ¬ P 31 → False
def C563 (P : Nat → Prop) : Prop := P 358 → P 20 → P 22 → P 24 → P 27 → P 31 → False
def C566 (P : Nat → Prop) : Prop := P 360 → P 20 → P 22 → P 24 → P 27 → P 31 → False
def C568 (P : Nat → Prop) : Prop := P 361 → ¬ P 20 → ¬ P 22 → ¬ P 24 → ¬ P 27 → ¬ P 31 → False
def C569 (P : Nat → Prop) : Prop := P 362 → P 20 → P 22 → P 24 → P 27 → P 31 → False
def C572 (P : Nat → Prop) : Prop := P 364 → P 20 → P 22 → P 24 → P 27 → P 31 → False
def C574 (P : Nat → Prop) : Prop := P 365 → ¬ P 20 → ¬ P 22 → ¬ P 24 → ¬ P 27 → ¬ P 31 → False
def C575 (P : Nat → Prop) : Prop := P 366 → P 20 → P 22 → P 24 → P 27 → P 31 → False
def C578 (P : Nat → Prop) : Prop := P 368 → P 20 → P 22 → P 24 → P 27 → P 31 → False
def C580 (P : Nat → Prop) : Prop := P 369 → ¬ P 20 → ¬ P 22 → ¬ P 24 → ¬ P 27 → ¬ P 31 → False
def C581 (P : Nat → Prop) : Prop := P 370 → P 20 → P 22 → P 24 → P 27 → P 31 → False
def C583 (P : Nat → Prop) : Prop := P 371 → ¬ P 20 → ¬ P 22 → ¬ P 24 → ¬ P 27 → ¬ P 31 → False
def C584 (P : Nat → Prop) : Prop := P 372 → P 20 → P 22 → P 24 → P 27 → P 31 → False
def C586 (P : Nat → Prop) : Prop := P 373 → ¬ P 20 → ¬ P 22 → ¬ P 24 → ¬ P 27 → ¬ P 31 → False
def C587 (P : Nat → Prop) : Prop := P 374 → P 20 → P 22 → P 24 → P 27 → P 31 → False
def C588 (P : Nat → Prop) : Prop := ¬ P 375 → ¬ P 376 → ¬ P 377 → ¬ P 378 → ¬ P 379 → ¬ P 380 → ¬ P 381 → ¬ P 382 → ¬ P 383 → ¬ P 384 → ¬ P 385 → ¬ P 386 → ¬ P 387 → ¬ P 388 → ¬ P 389 → ¬ P 390 → ¬ P 391 → ¬ P 392 → ¬ P 393 → ¬ P 394 → False
def C589 (P : Nat → Prop) : Prop := P 375 → P 21 → P 22 → P 25 → P 28 → P 32 → False
def C591 (P : Nat → Prop) : Prop := P 376 → P 21 → P 22 → P 25 → P 28 → P 32 → False
def C593 (P : Nat → Prop) : Prop := P 377 → ¬ P 21 → ¬ P 22 → ¬ P 25 → ¬ P 28 → ¬ P 32 → False
def C594 (P : Nat → Prop) : Prop := P 378 → P 21 → P 22 → P 25 → P 28 → P 32 → False
def C595 (P : Nat → Prop) : Prop := P 379 → P 21 → P 22 → P 25 → P 28 → P 32 → False
def C597 (P : Nat → Prop) : Prop := P 380 → P 21 → P 22 → P 25 → P 28 → P 32 → False
def C599 (P : Nat → Prop) : Prop := P 381 → ¬ P 21 → ¬ P 22 → ¬ P 25 → ¬ P 28 → ¬ P 32 → False
def C600 (P : Nat → Prop) : Prop := P 382 → P 21 → P 22 → P 25 → P 28 → P 32 → False
def C603 (P : Nat → Prop) : Prop := P 384 → P 21 → P 22 → P 25 → P 28 → P 32 → False
def C605 (P : Nat → Prop) : Prop := P 385 → ¬ P 21 → ¬ P 22 → ¬ P 25 → ¬ P 28 → ¬ P 32 → False
def C606 (P : Nat → Prop) : Prop := P 386 → P 21 → P 22 → P 25 → P 28 → P 32 → False
def C609 (P : Nat → Prop) : Prop := P 388 → P 21 → P 22 → P 25 → P 28 → P 32 → False
def C611 (P : Nat → Prop) : Prop := P 389 → ¬ P 21 → ¬ P 22 → ¬ P 25 → ¬ P 28 → ¬ P 32 → False
def C612 (P : Nat → Prop) : Prop := P 390 → P 21 → P 22 → P 25 → P 28 → P 32 → False
def C614 (P : Nat → Prop) : Prop := P 391 → ¬ P 21 → ¬ P 22 → ¬ P 25 → ¬ P 28 → ¬ P 32 → False
def C617 (P : Nat → Prop) : Prop := P 393 → ¬ P 21 → ¬ P 22 → ¬ P 25 → ¬ P 28 → ¬ P 32 → False
def C618 (P : Nat → Prop) : Prop := P 394 → P 21 → P 22 → P 25 → P 28 → P 32 → False
def C619 (P : Nat → Prop) : Prop := ¬ P 395 → ¬ P 396 → ¬ P 397 → ¬ P 398 → ¬ P 399 → ¬ P 400 → ¬ P 401 → ¬ P 402 → ¬ P 403 → ¬ P 404 → ¬ P 405 → ¬ P 406 → ¬ P 407 → ¬ P 408 → ¬ P 409 → ¬ P 410 → ¬ P 411 → ¬ P 412 → ¬ P 413 → ¬ P 414 → False
def C620 (P : Nat → Prop) : Prop := P 395 → P 23 → P 24 → P 25 → P 29 → P 33 → False
def C622 (P : Nat → Prop) : Prop := P 396 → P 23 → P 24 → P 25 → P 29 → P 33 → False
def C625 (P : Nat → Prop) : Prop := P 398 → P 23 → P 24 → P 25 → P 29 → P 33 → False
def C626 (P : Nat → Prop) : Prop := P 399 → P 23 → P 24 → P 25 → P 29 → P 33 → False
def C628 (P : Nat → Prop) : Prop := P 400 → P 23 → P 24 → P 25 → P 29 → P 33 → False
def C631 (P : Nat → Prop) : Prop := P 402 → P 23 → P 24 → P 25 → P 29 → P 33 → False
def C634 (P : Nat → Prop) : Prop := P 404 → P 23 → P 24 → P 25 → P 29 → P 33 → False
def C637 (P : Nat → Prop) : Prop := P 406 → P 23 → P 24 → P 25 → P 29 → P 33 → False
def C640 (P : Nat → Prop) : Prop := P 408 → P 23 → P 24 → P 25 → P 29 → P 33 → False
def C643 (P : Nat → Prop) : Prop := P 410 → P 23 → P 24 → P 25 → P 29 → P 33 → False
def C649 (P : Nat → Prop) : Prop := P 414 → P 23 → P 24 → P 25 → P 29 → P 33 → False
def C650 (P : Nat → Prop) : Prop := ¬ P 415 → ¬ P 416 → ¬ P 417 → ¬ P 418 → ¬ P 419 → ¬ P 420 → ¬ P 421 → ¬ P 422 → ¬ P 423 → ¬ P 424 → ¬ P 425 → ¬ P 426 → ¬ P 427 → ¬ P 428 → ¬ P 429 → ¬ P 430 → ¬ P 431 → ¬ P 432 → ¬ P 433 → ¬ P 434 → False
def C651 (P : Nat → Prop) : Prop := P 415 → P 26 → P 27 → P 28 → P 29 → P 34 → False
def C653 (P : Nat → Prop) : Prop := P 416 → P 26 → P 27 → P 28 → P 29 → P 34 → False
def C656 (P : Nat → Prop) : Prop := P 418 → P 26 → P 27 → P 28 → P 29 → P 34 → False
def C657 (P : Nat → Prop) : Prop := P 419 → P 26 → P 27 → P 28 → P 29 → P 34 → False
def C659 (P : Nat → Prop) : Prop := P 420 → P 26 → P 27 → P 28 → P 29 → P 34 → False
def C662 (P : Nat → Prop) : Prop := P 422 → P 26 → P 27 → P 28 → P 29 → P 34 → False
def C663 (P : Nat → Prop) : Prop := P 423 → P 26 → P 27 → P 28 → P 29 → P 34 → False
def C665 (P : Nat → Prop) : Prop := P 424 → P 26 → P 27 → P 28 → P 29 → P 34 → False
def C668 (P : Nat → Prop) : Prop := P 426 → P 26 → P 27 → P 28 → P 29 → P 34 → False
def C671 (P : Nat → Prop) : Prop := P 428 → P 26 → P 27 → P 28 → P 29 → P 34 → False
def C674 (P : Nat → Prop) : Prop := P 430 → P 26 → P 27 → P 28 → P 29 → P 34 → False
def C675 (P : Nat → Prop) : Prop := P 431 → P 26 → P 27 → P 28 → P 29 → P 34 → False
def C680 (P : Nat → Prop) : Prop := P 434 → P 26 → P 27 → P 28 → P 29 → P 34 → False
def C712 (P : Nat → Prop) : Prop := ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 3 → ¬ P 4 → ¬ P 5 → ¬ P 6 → ¬ P 7 → ¬ P 8 → ¬ P 9 → ¬ P 10 → ¬ P 11 → ¬ P 12 → ¬ P 13 → ¬ P 14 → ¬ P 15 → P 16 → P 17 → P 18 → P 19 → ¬ P 20 → ¬ P 21 → ¬ P 22 → ¬ P 23 → ¬ P 24 → ¬ P 25 → P 26 → P 27 → P 28 → P 29 → P 30 → P 31 → P 32 → P 33 → P 34 → False
def C713 (P : Nat → Prop) : Prop := ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 3 → ¬ P 4 → ¬ P 5 → ¬ P 6 → ¬ P 7 → ¬ P 8 → ¬ P 9 → ¬ P 10 → ¬ P 11 → ¬ P 12 → ¬ P 13 → ¬ P 14 → ¬ P 15 → P 16 → P 17 → P 18 → P 19 → ¬ P 20 → ¬ P 21 → ¬ P 22 → ¬ P 23 → ¬ P 24 → P 25 → P 26 → P 27 → P 28 → P 29 → P 30 → P 31 → P 32 → P 33 → P 34 → False
def C714 (P : Nat → Prop) : Prop := ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 3 → ¬ P 4 → ¬ P 5 → ¬ P 6 → ¬ P 7 → ¬ P 8 → ¬ P 9 → ¬ P 10 → ¬ P 11 → ¬ P 12 → ¬ P 13 → ¬ P 14 → P 15 → P 16 → P 17 → P 18 → P 19 → ¬ P 20 → ¬ P 21 → ¬ P 22 → ¬ P 23 → ¬ P 24 → P 25 → P 26 → P 27 → P 28 → P 29 → P 30 → P 31 → P 32 → P 33 → P 34 → False
def C715 (P : Nat → Prop) : Prop := ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 3 → ¬ P 4 → ¬ P 5 → ¬ P 6 → ¬ P 7 → ¬ P 8 → ¬ P 9 → ¬ P 10 → ¬ P 11 → ¬ P 12 → ¬ P 13 → ¬ P 14 → P 15 → P 16 → P 17 → P 18 → P 19 → ¬ P 20 → ¬ P 21 → ¬ P 22 → ¬ P 23 → P 24 → P 25 → P 26 → P 27 → P 28 → P 29 → P 30 → P 31 → P 32 → P 33 → P 34 → False
def C716 (P : Nat → Prop) : Prop := ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 3 → ¬ P 4 → ¬ P 5 → ¬ P 6 → ¬ P 7 → ¬ P 8 → ¬ P 9 → ¬ P 10 → ¬ P 11 → ¬ P 12 → P 13 → P 14 → P 15 → P 16 → P 17 → P 18 → P 19 → ¬ P 20 → ¬ P 21 → ¬ P 22 → P 23 → P 24 → P 25 → P 26 → P 27 → P 28 → P 29 → P 30 → P 31 → P 32 → P 33 → P 34 → False
def C717 (P : Nat → Prop) : Prop := ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 3 → ¬ P 4 → ¬ P 5 → ¬ P 6 → ¬ P 7 → ¬ P 8 → P 9 → ¬ P 10 → ¬ P 11 → ¬ P 12 → ¬ P 13 → ¬ P 14 → P 15 → P 16 → P 17 → P 18 → P 19 → ¬ P 20 → ¬ P 21 → ¬ P 22 → ¬ P 23 → ¬ P 24 → P 25 → P 26 → P 27 → P 28 → P 29 → P 30 → P 31 → P 32 → P 33 → P 34 → False
def C718 (P : Nat → Prop) : Prop := ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 3 → ¬ P 4 → ¬ P 5 → ¬ P 6 → ¬ P 7 → ¬ P 8 → P 9 → ¬ P 10 → ¬ P 11 → ¬ P 12 → ¬ P 13 → P 14 → P 15 → P 16 → P 17 → P 18 → P 19 → ¬ P 20 → ¬ P 21 → ¬ P 22 → P 23 → P 24 → P 25 → P 26 → P 27 → P 28 → P 29 → P 30 → P 31 → P 32 → P 33 → P 34 → False
def C719 (P : Nat → Prop) : Prop := ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 3 → ¬ P 4 → ¬ P 5 → ¬ P 6 → ¬ P 7 → ¬ P 8 → P 9 → ¬ P 10 → ¬ P 11 → ¬ P 12 → P 13 → P 14 → P 15 → P 16 → P 17 → P 18 → P 19 → ¬ P 20 → ¬ P 21 → ¬ P 22 → P 23 → P 24 → P 25 → P 26 → P 27 → P 28 → P 29 → P 30 → P 31 → P 32 → P 33 → P 34 → False
def C720 (P : Nat → Prop) : Prop := ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 3 → ¬ P 4 → ¬ P 5 → ¬ P 6 → ¬ P 7 → P 8 → P 9 → ¬ P 10 → ¬ P 11 → ¬ P 12 → P 13 → P 14 → P 15 → P 16 → P 17 → P 18 → P 19 → ¬ P 20 → ¬ P 21 → ¬ P 22 → P 23 → P 24 → P 25 → P 26 → P 27 → P 28 → P 29 → P 30 → P 31 → P 32 → P 33 → P 34 → False
def C721 (P : Nat → Prop) : Prop := ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 3 → ¬ P 4 → ¬ P 5 → ¬ P 6 → P 7 → P 8 → P 9 → ¬ P 10 → ¬ P 11 → ¬ P 12 → P 13 → P 14 → P 15 → P 16 → P 17 → P 18 → P 19 → ¬ P 20 → ¬ P 21 → ¬ P 22 → P 23 → P 24 → P 25 → P 26 → P 27 → P 28 → P 29 → P 30 → P 31 → P 32 → P 33 → P 34 → False
def C723 (P : Nat → Prop) : Prop := P 433 → P 341 → False
def C724 (P : Nat → Prop) : Prop := P 433 → P 157 → False
def C725 (P : Nat → Prop) : Prop := P 429 → P 361 → False
def C726 (P : Nat → Prop) : Prop := P 429 → P 177 → False
def C727 (P : Nat → Prop) : Prop := P 425 → P 381 → False
def C728 (P : Nat → Prop) : Prop := P 425 → P 197 → False
def C729 (P : Nat → Prop) : Prop := P 418 → P 318 → False
def C730 (P : Nat → Prop) : Prop := P 418 → P 317 → False
def C731 (P : Nat → Prop) : Prop := P 417 → P 318 → False
def C732 (P : Nat → Prop) : Prop := P 417 → P 317 → False
def C733 (P : Nat → Prop) : Prop := P 413 → P 345 → False
def C736 (P : Nat → Prop) : Prop := P 405 → P 385 → False
def C739 (P : Nat → Prop) : Prop := P 401 → P 217 → False
def C744 (P : Nat → Prop) : Prop := P 378 → P 278 → False
def C745 (P : Nat → Prop) : Prop := P 377 → P 278 → False
def C747 (P : Nat → Prop) : Prop := P 373 → P 353 → False
def C748 (P : Nat → Prop) : Prop := P 370 → P 78 → False
def C750 (P : Nat → Prop) : Prop := P 358 → P 258 → False
def C751 (P : Nat → Prop) : Prop := P 357 → P 258 → False
def C755 (P : Nat → Prop) : Prop := P 350 → P 58 → False
def C756 (P : Nat → Prop) : Prop := P 349 → P 58 → False
def C757 (P : Nat → Prop) : Prop := P 349 → P 57 → False
def C758 (P : Nat → Prop) : Prop := P 341 → P 157 → False
def C759 (P : Nat → Prop) : Prop := P 338 → P 238 → False
def C760 (P : Nat → Prop) : Prop := P 337 → P 237 → False
def C761 (P : Nat → Prop) : Prop := P 333 → P 241 → False
def C762 (P : Nat → Prop) : Prop := P 333 → P 161 → False
def C763 (P : Nat → Prop) : Prop := P 329 → P 261 → False
def C764 (P : Nat → Prop) : Prop := P 329 → P 181 → False
def C765 (P : Nat → Prop) : Prop := P 325 → P 281 → False
def C766 (P : Nat → Prop) : Prop := P 325 → P 201 → False
def C767 (P : Nat → Prop) : Prop := P 314 → P 102 → False
def C768 (P : Nat → Prop) : Prop := P 313 → P 245 → False
def C769 (P : Nat → Prop) : Prop := P 313 → P 102 → False
def C770 (P : Nat → Prop) : Prop := P 310 → P 122 → False
def C771 (P : Nat → Prop) : Prop := P 309 → P 265 → False
def C772 (P : Nat → Prop) : Prop := P 309 → P 121 → False
def C773 (P : Nat → Prop) : Prop := P 274 → P 254 → False
def C774 (P : Nat → Prop) : Prop := P 274 → P 253 → False
def C775 (P : Nat → Prop) : Prop := P 273 → P 254 → False
def C776 (P : Nat → Prop) : Prop := P 273 → P 253 → False
def C779 (P : Nat → Prop) : Prop := P 270 → P 82 → False
def C780 (P : Nat → Prop) : Prop := P 269 → P 81 → False
def C783 (P : Nat → Prop) : Prop := P 250 → P 62 → False
def C784 (P : Nat → Prop) : Prop := P 249 → P 61 → False
def C785 (P : Nat → Prop) : Prop := P 246 → P 102 → False
def C792 (P : Nat → Prop) : Prop := P 229 → P 185 → False
def C800 (P : Nat → Prop) : Prop := P 194 → P 46 → False
def C802 (P : Nat → Prop) : Prop := P 193 → P 173 → False
def C803 (P : Nat → Prop) : Prop := P 192 → P 44 → False
def C804 (P : Nat → Prop) : Prop := P 190 → P 86 → False
def C806 (P : Nat → Prop) : Prop := P 187 → P 83 → False
def C807 (P : Nat → Prop) : Prop := P 184 → P 124 → False
def C809 (P : Nat → Prop) : Prop := P 174 → P 46 → False
def C811 (P : Nat → Prop) : Prop := P 170 → P 66 → False
def C812 (P : Nat → Prop) : Prop := P 169 → P 65 → False
def C817 (P : Nat → Prop) : Prop := P 132 → P 48 → False
def C821 (P : Nat → Prop) : Prop := P 112 → P 48 → False
def C822 (P : Nat → Prop) : Prop := P 110 → P 70 → False
def C823 (P : Nat → Prop) : Prop := P 109 → P 69 → False
def C825 (P : Nat → Prop) : Prop := P 94 → P 74 → False
def C826 (P : Nat → Prop) : Prop := P 94 → P 73 → False
def C827 (P : Nat → Prop) : Prop := P 94 → P 54 → False
def C828 (P : Nat → Prop) : Prop := P 93 → P 74 → False
def C829 (P : Nat → Prop) : Prop := P 93 → P 73 → False
def C830 (P : Nat → Prop) : Prop := P 93 → P 53 → False
def C831 (P : Nat → Prop) : Prop := P 92 → P 72 → False
def C832 (P : Nat → Prop) : Prop := P 92 → P 52 → False
def C834 (P : Nat → Prop) : Prop := P 74 → P 54 → False
def C837 (P : Nat → Prop) : Prop := P 73 → P 53 → False
def C838 (P : Nat → Prop) : Prop := P 72 → P 52 → False
def C860 (P : Nat → Prop) : Prop := P 434 → P 334 → P 9 → False
def C861 (P : Nat → Prop) : Prop := P 434 → P 333 → P 9 → False
def C862 (P : Nat → Prop) : Prop := P 434 → P 333 → ¬ P 9 → False
def C863 (P : Nat → Prop) : Prop := P 434 → P 34 → ¬ P 28 → False
def C866 (P : Nat → Prop) : Prop := P 433 → P 361 → P 34 → False
def C867 (P : Nat → Prop) : Prop := P 433 → P 349 → P 23 → False
def C868 (P : Nat → Prop) : Prop := P 433 → P 345 → P 31 → False
def C870 (P : Nat → Prop) : Prop := P 433 → P 337 → P 25 → False
def C872 (P : Nat → Prop) : Prop := P 433 → P 334 → P 9 → False
def C873 (P : Nat → Prop) : Prop := P 433 → P 333 → P 9 → False
def C874 (P : Nat → Prop) : Prop := P 433 → P 333 → ¬ P 9 → False
def C875 (P : Nat → Prop) : Prop := P 433 → P 241 → ¬ P 2 → False
def C877 (P : Nat → Prop) : Prop := P 433 → P 237 → P 25 → False
def C878 (P : Nat → Prop) : Prop := P 433 → P 177 → P 34 → False
def C879 (P : Nat → Prop) : Prop := P 433 → P 161 → ¬ P 2 → False
def C881 (P : Nat → Prop) : Prop := P 433 → P 34 → ¬ P 28 → False
def C882 (P : Nat → Prop) : Prop := P 432 → P 34 → P 27 → False
def C883 (P : Nat → Prop) : Prop := P 432 → ¬ P 28 → ¬ P 29 → False
def C885 (P : Nat → Prop) : Prop := P 431 → P 29 → P 27 → False
def C886 (P : Nat → Prop) : Prop := P 431 → ¬ P 27 → ¬ P 29 → False
def C887 (P : Nat → Prop) : Prop := P 430 → P 34 → ¬ P 28 → False
def C888 (P : Nat → Prop) : Prop := P 430 → P 28 → ¬ P 26 → False
def C889 (P : Nat → Prop) : Prop := P 429 → P 409 → P 30 → False
def C890 (P : Nat → Prop) : Prop := P 429 → P 369 → P 24 → False
def C891 (P : Nat → Prop) : Prop := P 429 → P 357 → P 25 → False
def C893 (P : Nat → Prop) : Prop := P 429 → P 261 → ¬ P 3 → False
def C895 (P : Nat → Prop) : Prop := P 429 → P 257 → P 25 → False
def C897 (P : Nat → Prop) : Prop := P 429 → P 181 → ¬ P 3 → False
def C899 (P : Nat → Prop) : Prop := P 429 → P 84 → P 10 → False
def C900 (P : Nat → Prop) : Prop := P 429 → P 34 → ¬ P 28 → False
def C901 (P : Nat → Prop) : Prop := P 429 → P 28 → ¬ P 26 → False
def C903 (P : Nat → Prop) : Prop := P 428 → P 28 → ¬ P 26 → False
def C904 (P : Nat → Prop) : Prop := P 428 → ¬ P 28 → ¬ P 29 → False
def C905 (P : Nat → Prop) : Prop := P 427 → P 29 → P 28 → False
def C906 (P : Nat → Prop) : Prop := P 427 → ¬ P 26 → ¬ P 29 → False
def C907 (P : Nat → Prop) : Prop := P 426 → P 34 → ¬ P 27 → False
def C908 (P : Nat → Prop) : Prop := P 426 → P 27 → ¬ P 26 → False
def C909 (P : Nat → Prop) : Prop := P 425 → P 405 → P 30 → False
def C910 (P : Nat → Prop) : Prop := P 425 → P 389 → P 25 → False
def C911 (P : Nat → Prop) : Prop := P 425 → P 385 → P 22 → False
def C912 (P : Nat → Prop) : Prop := P 425 → P 377 → P 24 → False
def C916 (P : Nat → Prop) : Prop := P 425 → P 277 → P 21 → False
def C917 (P : Nat → Prop) : Prop := P 425 → P 201 → ¬ P 3 → False
def C919 (P : Nat → Prop) : Prop := P 425 → P 177 → P 29 → False
def C920 (P : Nat → Prop) : Prop := P 425 → P 84 → P 11 → False
def C921 (P : Nat → Prop) : Prop := P 425 → P 34 → ¬ P 27 → False
def C922 (P : Nat → Prop) : Prop := P 425 → P 27 → ¬ P 26 → False
def C924 (P : Nat → Prop) : Prop := P 424 → P 27 → ¬ P 26 → False
def C925 (P : Nat → Prop) : Prop := P 424 → ¬ P 27 → ¬ P 29 → False
def C926 (P : Nat → Prop) : Prop := P 423 → P 29 → P 27 → False
def C927 (P : Nat → Prop) : Prop := P 423 → ¬ P 26 → ¬ P 29 → False
def C929 (P : Nat → Prop) : Prop := P 422 → P 34 → ¬ P 27 → False
def C930 (P : Nat → Prop) : Prop := P 422 → P 27 → ¬ P 26 → False
def C931 (P : Nat → Prop) : Prop := P 421 → P 361 → P 28 → False
def C933 (P : Nat → Prop) : Prop := P 421 → P 317 → P 26 → False
def C935 (P : Nat → Prop) : Prop := P 421 → P 221 → ¬ P 6 → False
def C936 (P : Nat → Prop) : Prop := P 421 → P 201 → P 193 → False
def C937 (P : Nat → Prop) : Prop := P 421 → P 197 → P 27 → False
def C938 (P : Nat → Prop) : Prop := P 421 → P 177 → P 28 → False
def C939 (P : Nat → Prop) : Prop := P 421 → P 124 → P 13 → False
def C940 (P : Nat → Prop) : Prop := P 421 → P 34 → ¬ P 27 → False
def C941 (P : Nat → Prop) : Prop := P 421 → P 27 → ¬ P 26 → False
def C942 (P : Nat → Prop) : Prop := P 420 → P 27 → ¬ P 26 → False
def C943 (P : Nat → Prop) : Prop := P 420 → ¬ P 27 → ¬ P 28 → False
def C944 (P : Nat → Prop) : Prop := P 419 → P 28 → P 27 → False
def C945 (P : Nat → Prop) : Prop := P 419 → ¬ P 26 → ¬ P 28 → False
def C946 (P : Nat → Prop) : Prop := P 418 → P 27 → ¬ P 26 → False
def C947 (P : Nat → Prop) : Prop := P 417 → P 321 → P 12 → False
def C948 (P : Nat → Prop) : Prop := P 417 → P 305 → P 273 → False
def C952 (P : Nat → Prop) : Prop := P 417 → P 27 → ¬ P 26 → False
def C953 (P : Nat → Prop) : Prop := P 416 → P 27 → ¬ P 26 → False
def C954 (P : Nat → Prop) : Prop := P 416 → ¬ P 27 → ¬ P 28 → False
def C955 (P : Nat → Prop) : Prop := P 415 → P 28 → P 27 → False
def C956 (P : Nat → Prop) : Prop := P 415 → ¬ P 26 → ¬ P 28 → False
def C958 (P : Nat → Prop) : Prop := P 414 → P 313 → ¬ P 9 → False
def C959 (P : Nat → Prop) : Prop := P 414 → P 30 → ¬ P 21 → False
def C960 (P : Nat → Prop) : Prop := P 414 → P 26 → ¬ P 20 → False
def C961 (P : Nat → Prop) : Prop := P 413 → P 393 → P 31 → False
def C962 (P : Nat → Prop) : Prop := P 413 → P 365 → P 28 → False
def C963 (P : Nat → Prop) : Prop := P 413 → P 349 → P 31 → False
def C965 (P : Nat → Prop) : Prop := P 413 → P 313 → P 9 → False
def C966 (P : Nat → Prop) : Prop := P 413 → P 313 → ¬ P 9 → False
def C967 (P : Nat → Prop) : Prop := P 413 → P 245 → ¬ P 5 → False
def C968 (P : Nat → Prop) : Prop := P 413 → P 241 → P 72 → False
def C971 (P : Nat → Prop) : Prop := P 413 → P 68 → P 10 → False
def C975 (P : Nat → Prop) : Prop := P 412 → P 33 → P 24 → False
def C976 (P : Nat → Prop) : Prop := P 411 → P 29 → P 24 → False
def C977 (P : Nat → Prop) : Prop := P 410 → P 25 → ¬ P 23 → False
def C982 (P : Nat → Prop) : Prop := P 409 → P 25 → ¬ P 23 → False
def C983 (P : Nat → Prop) : Prop := P 408 → P 25 → ¬ P 23 → False
def C984 (P : Nat → Prop) : Prop := P 407 → P 29 → P 25 → False
def C985 (P : Nat → Prop) : Prop := P 406 → P 24 → ¬ P 23 → False
def C986 (P : Nat → Prop) : Prop := P 405 → P 389 → P 28 → False
def C987 (P : Nat → Prop) : Prop := P 405 → P 373 → P 317 → False
def C988 (P : Nat → Prop) : Prop := P 405 → P 369 → P 30 → False
def C989 (P : Nat → Prop) : Prop := P 405 → P 365 → P 30 → False
def C995 (P : Nat → Prop) : Prop := P 405 → P 24 → ¬ P 23 → False
def C996 (P : Nat → Prop) : Prop := P 404 → P 24 → ¬ P 23 → False
def C997 (P : Nat → Prop) : Prop := P 403 → P 29 → P 24 → False
def C998 (P : Nat → Prop) : Prop := P 402 → P 24 → ¬ P 23 → False
def C999 (P : Nat → Prop) : Prop := P 401 → P 317 → P 22 → False
def C1000 (P : Nat → Prop) : Prop := P 401 → P 221 → ¬ P 3 → False
def C1001 (P : Nat → Prop) : Prop := P 401 → P 184 → P 13 → False
def C1002 (P : Nat → Prop) : Prop := P 401 → P 24 → ¬ P 23 → False
def C1003 (P : Nat → Prop) : Prop := P 400 → P 24 → ¬ P 23 → False
def C1004 (P : Nat → Prop) : Prop := P 399 → P 25 → P 24 → False
def C1005 (P : Nat → Prop) : Prop := P 398 → P 24 → ¬ P 23 → False
def C1006 (P : Nat → Prop) : Prop := P 397 → P 317 → P 22 → False
def C1007 (P : Nat → Prop) : Prop := P 397 → P 221 → ¬ P 3 → False
def C1008 (P : Nat → Prop) : Prop := P 397 → P 217 → ¬ P 3 → False
def C1009 (P : Nat → Prop) : Prop := P 397 → P 24 → ¬ P 23 → False
def C1010 (P : Nat → Prop) : Prop := P 396 → P 24 → ¬ P 23 → False
def C1011 (P : Nat → Prop) : Prop := P 395 → P 25 → P 24 → False
def C1014 (P : Nat → Prop) : Prop := P 394 → P 38 → P 29 → False
def C1015 (P : Nat → Prop) : Prop := P 394 → P 32 → ¬ P 25 → False
def C1017 (P : Nat → Prop) : Prop := P 394 → P 26 → ¬ P 20 → False
def C1019 (P : Nat → Prop) : Prop := P 393 → P 373 → P 29 → False
def C1020 (P : Nat → Prop) : Prop := P 393 → P 98 → P 31 → False
def C1022 (P : Nat → Prop) : Prop := P 393 → P 32 → ¬ P 25 → False
def C1023 (P : Nat → Prop) : Prop := P 392 → P 32 → P 22 → False
def C1024 (P : Nat → Prop) : Prop := P 392 → ¬ P 25 → ¬ P 28 → False
def C1025 (P : Nat → Prop) : Prop := P 391 → P 278 → ¬ P 28 → False
def C1026 (P : Nat → Prop) : Prop := P 391 → P 28 → P 22 → False
def C1027 (P : Nat → Prop) : Prop := P 390 → P 38 → P 29 → False
def C1028 (P : Nat → Prop) : Prop := P 390 → P 32 → ¬ P 25 → False
def C1029 (P : Nat → Prop) : Prop := P 390 → P 25 → ¬ P 21 → False
def C1032 (P : Nat → Prop) : Prop := P 389 → P 32 → ¬ P 25 → False
def C1033 (P : Nat → Prop) : Prop := P 389 → P 25 → ¬ P 21 → False
def C1034 (P : Nat → Prop) : Prop := P 388 → P 25 → ¬ P 21 → False
def C1035 (P : Nat → Prop) : Prop := P 388 → ¬ P 25 → ¬ P 28 → False
def C1036 (P : Nat → Prop) : Prop := P 387 → P 28 → P 25 → False
def C1037 (P : Nat → Prop) : Prop := P 387 → ¬ P 21 → ¬ P 28 → False
def C1038 (P : Nat → Prop) : Prop := P 386 → P 32 → ¬ P 22 → False
def C1039 (P : Nat → Prop) : Prop := P 386 → P 22 → ¬ P 21 → False
def C1043 (P : Nat → Prop) : Prop := P 385 → P 32 → ¬ P 22 → False
def C1044 (P : Nat → Prop) : Prop := P 385 → P 22 → ¬ P 21 → False
def C1045 (P : Nat → Prop) : Prop := P 384 → P 22 → ¬ P 21 → False
def C1046 (P : Nat → Prop) : Prop := P 384 → ¬ P 22 → ¬ P 28 → False
def C1047 (P : Nat → Prop) : Prop := P 383 → P 28 → P 22 → False
def C1048 (P : Nat → Prop) : Prop := P 383 → ¬ P 21 → ¬ P 28 → False
def C1049 (P : Nat → Prop) : Prop := P 382 → P 278 → ¬ P 21 → False
def C1050 (P : Nat → Prop) : Prop := P 382 → P 22 → ¬ P 21 → False
def C1052 (P : Nat → Prop) : Prop := P 381 → P 278 → ¬ P 21 → False
def C1056 (P : Nat → Prop) : Prop := P 381 → P 22 → ¬ P 21 → False
def C1057 (P : Nat → Prop) : Prop := P 380 → P 22 → ¬ P 21 → False
def C1058 (P : Nat → Prop) : Prop := P 380 → ¬ P 22 → ¬ P 25 → False
def C1059 (P : Nat → Prop) : Prop := P 379 → P 25 → P 22 → False
def C1060 (P : Nat → Prop) : Prop := P 379 → ¬ P 21 → ¬ P 25 → False
def C1061 (P : Nat → Prop) : Prop := P 378 → P 22 → ¬ P 21 → False
def C1062 (P : Nat → Prop) : Prop := P 377 → P 357 → P 26 → False
def C1066 (P : Nat → Prop) : Prop := P 377 → P 22 → ¬ P 21 → False
def C1067 (P : Nat → Prop) : Prop := P 376 → P 22 → ¬ P 21 → False
def C1068 (P : Nat → Prop) : Prop := P 376 → ¬ P 22 → ¬ P 25 → False
def C1069 (P : Nat → Prop) : Prop := P 375 → P 25 → P 22 → False
def C1070 (P : Nat → Prop) : Prop := P 375 → ¬ P 21 → ¬ P 25 → False
def C1071 (P : Nat → Prop) : Prop := P 374 → P 78 → ¬ P 8 → False
def C1073 (P : Nat → Prop) : Prop := P 374 → P 31 → ¬ P 24 → False
def C1075 (P : Nat → Prop) : Prop := P 374 → P 26 → ¬ P 21 → False
def C1077 (P : Nat → Prop) : Prop := P 373 → P 273 → P 8 → False
def C1078 (P : Nat → Prop) : Prop := P 373 → P 273 → ¬ P 8 → False
def C1082 (P : Nat → Prop) : Prop := P 373 → P 31 → ¬ P 24 → False
def C1083 (P : Nat → Prop) : Prop := P 372 → P 31 → P 22 → False
def C1084 (P : Nat → Prop) : Prop := P 372 → ¬ P 24 → ¬ P 27 → False
def C1085 (P : Nat → Prop) : Prop := P 371 → P 258 → ¬ P 27 → False
def C1086 (P : Nat → Prop) : Prop := P 371 → P 27 → P 22 → False
def C1087 (P : Nat → Prop) : Prop := P 370 → P 31 → ¬ P 24 → False
def C1088 (P : Nat → Prop) : Prop := P 370 → P 24 → ¬ P 20 → False
def C1089 (P : Nat → Prop) : Prop := P 369 → P 353 → P 29 → False
def C1093 (P : Nat → Prop) : Prop := P 369 → P 31 → ¬ P 24 → False
def C1094 (P : Nat → Prop) : Prop := P 369 → P 24 → ¬ P 20 → False
def C1095 (P : Nat → Prop) : Prop := P 368 → P 24 → ¬ P 20 → False
def C1096 (P : Nat → Prop) : Prop := P 368 → ¬ P 24 → ¬ P 27 → False
def C1097 (P : Nat → Prop) : Prop := P 367 → P 27 → P 24 → False
def C1098 (P : Nat → Prop) : Prop := P 367 → ¬ P 20 → ¬ P 27 → False
def C1099 (P : Nat → Prop) : Prop := P 366 → P 78 → ¬ P 27 → False
def C1100 (P : Nat → Prop) : Prop := P 366 → P 31 → ¬ P 22 → False
def C1101 (P : Nat → Prop) : Prop := P 366 → P 22 → ¬ P 20 → False
def C1102 (P : Nat → Prop) : Prop := P 365 → P 345 → P 28 → False
def C1106 (P : Nat → Prop) : Prop := P 365 → P 184 → P 10 → False
def C1107 (P : Nat → Prop) : Prop := P 365 → P 111 → P 9 → False
def C1108 (P : Nat → Prop) : Prop := P 365 → P 31 → ¬ P 22 → False
def C1109 (P : Nat → Prop) : Prop := P 365 → P 22 → ¬ P 20 → False
def C1110 (P : Nat → Prop) : Prop := P 364 → P 22 → ¬ P 20 → False
def C1111 (P : Nat → Prop) : Prop := P 364 → ¬ P 22 → ¬ P 27 → False
def C1112 (P : Nat → Prop) : Prop := P 363 → P 27 → P 22 → False
def C1113 (P : Nat → Prop) : Prop := P 363 → ¬ P 20 → ¬ P 27 → False
def C1114 (P : Nat → Prop) : Prop := P 362 → P 258 → ¬ P 20 → False
def C1115 (P : Nat → Prop) : Prop := P 362 → P 22 → ¬ P 20 → False
def C1116 (P : Nat → Prop) : Prop := P 361 → P 329 → P 9 → False
def C1119 (P : Nat → Prop) : Prop := P 361 → P 258 → ¬ P 20 → False
def C1124 (P : Nat → Prop) : Prop := P 361 → P 84 → P 10 → False
def C1125 (P : Nat → Prop) : Prop := P 361 → P 22 → ¬ P 20 → False
def C1126 (P : Nat → Prop) : Prop := P 360 → P 22 → ¬ P 20 → False
def C1127 (P : Nat → Prop) : Prop := P 360 → ¬ P 22 → ¬ P 24 → False
def C1128 (P : Nat → Prop) : Prop := P 359 → P 24 → P 22 → False
def C1129 (P : Nat → Prop) : Prop := P 359 → ¬ P 20 → ¬ P 24 → False
def C1130 (P : Nat → Prop) : Prop := P 358 → P 22 → ¬ P 20 → False
def C1132 (P : Nat → Prop) : Prop := P 357 → P 329 → P 15 → False
def C1136 (P : Nat → Prop) : Prop := P 357 → P 22 → ¬ P 20 → False
def C1137 (P : Nat → Prop) : Prop := P 356 → P 22 → ¬ P 20 → False
def C1138 (P : Nat → Prop) : Prop := P 356 → ¬ P 22 → ¬ P 24 → False
def C1139 (P : Nat → Prop) : Prop := P 355 → P 24 → P 22 → False
def C1140 (P : Nat → Prop) : Prop := P 355 → ¬ P 20 → ¬ P 24 → False
def C1142 (P : Nat → Prop) : Prop := P 354 → P 58 → ¬ P 30 → False
def C1144 (P : Nat → Prop) : Prop := P 353 → P 273 → P 8 → False
def C1145 (P : Nat → Prop) : Prop := P 353 → P 253 → P 7 → False
def C1147 (P : Nat → Prop) : Prop := P 353 → P 192 → P 11 → False
def C1149 (P : Nat → Prop) : Prop := P 353 → P 112 → P 11 → False
def C1150 (P : Nat → Prop) : Prop := P 353 → P 71 → ¬ P 7 → False
def C1151 (P : Nat → Prop) : Prop := P 353 → P 57 → P 30 → False
def C1152 (P : Nat → Prop) : Prop := P 353 → P 51 → ¬ P 7 → False
def C1156 (P : Nat → Prop) : Prop := P 352 → P 30 → P 21 → False
def C1157 (P : Nat → Prop) : Prop := P 352 → ¬ P 23 → ¬ P 26 → False
def C1158 (P : Nat → Prop) : Prop := P 351 → P 26 → P 21 → False
def C1159 (P : Nat → Prop) : Prop := P 351 → ¬ P 21 → ¬ P 26 → False
def C1177 (P : Nat → Prop) : Prop := P 348 → ¬ P 23 → ¬ P 26 → False
def C1178 (P : Nat → Prop) : Prop := P 347 → P 26 → P 23 → False
def C1179 (P : Nat → Prop) : Prop := P 347 → ¬ P 20 → ¬ P 26 → False
def C1180 (P : Nat → Prop) : Prop := P 346 → P 58 → ¬ P 26 → False
def C1183 (P : Nat → Prop) : Prop := P 345 → P 313 → P 9 → False
def C1189 (P : Nat → Prop) : Prop := P 345 → P 68 → P 10 → False
def C1192 (P : Nat → Prop) : Prop := P 345 → P 57 → P 10 → False
def C1196 (P : Nat → Prop) : Prop := P 344 → ¬ P 21 → ¬ P 26 → False
def C1197 (P : Nat → Prop) : Prop := P 343 → P 26 → P 21 → False
def C1198 (P : Nat → Prop) : Prop := P 343 → ¬ P 20 → ¬ P 26 → False
def C1199 (P : Nat → Prop) : Prop := P 342 → P 238 → ¬ P 20 → False
def C1202 (P : Nat → Prop) : Prop := P 341 → P 237 → P 20 → False
def C1205 (P : Nat → Prop) : Prop := P 341 → P 64 → P 10 → False
def C1206 (P : Nat → Prop) : Prop := P 341 → P 57 → P 23 → False
def C1210 (P : Nat → Prop) : Prop := P 340 → ¬ P 21 → ¬ P 23 → False
def C1211 (P : Nat → Prop) : Prop := P 339 → P 23 → P 21 → False
def C1212 (P : Nat → Prop) : Prop := P 339 → ¬ P 20 → ¬ P 23 → False
def C1217 (P : Nat → Prop) : Prop := P 337 → P 157 → ¬ P 2 → False
def C1221 (P : Nat → Prop) : Prop := P 336 → ¬ P 21 → ¬ P 23 → False
def C1222 (P : Nat → Prop) : Prop := P 335 → P 23 → P 21 → False
def C1223 (P : Nat → Prop) : Prop := P 335 → ¬ P 20 → ¬ P 23 → False
def C1226 (P : Nat → Prop) : Prop := P 334 → P 34 → ¬ P 18 → False
def C1228 (P : Nat → Prop) : Prop := P 334 → P 18 → ¬ P 17 → False
def C1230 (P : Nat → Prop) : Prop := P 333 → P 313 → P 31 → False
def C1231 (P : Nat → Prop) : Prop := P 333 → P 261 → P 34 → False
def C1233 (P : Nat → Prop) : Prop := P 333 → P 249 → P 13 → False
def C1234 (P : Nat → Prop) : Prop := P 333 → P 245 → P 31 → False
def C1236 (P : Nat → Prop) : Prop := P 333 → P 237 → P 15 → False
def C1240 (P : Nat → Prop) : Prop := P 333 → P 165 → P 27 → False
def C1241 (P : Nat → Prop) : Prop := P 333 → P 157 → P 9 → False
def C1242 (P : Nat → Prop) : Prop := P 333 → P 34 → ¬ P 18 → False
def C1243 (P : Nat → Prop) : Prop := P 333 → P 18 → ¬ P 17 → False
def C1244 (P : Nat → Prop) : Prop := P 332 → P 34 → P 17 → False
def C1245 (P : Nat → Prop) : Prop := P 332 → P 18 → ¬ P 17 → False
def C1246 (P : Nat → Prop) : Prop := P 332 → ¬ P 18 → ¬ P 19 → False
def C1247 (P : Nat → Prop) : Prop := P 331 → P 19 → P 18 → False
def C1249 (P : Nat → Prop) : Prop := P 331 → ¬ P 17 → ¬ P 19 → False
def C1250 (P : Nat → Prop) : Prop := P 330 → P 34 → ¬ P 18 → False
def C1251 (P : Nat → Prop) : Prop := P 330 → P 18 → ¬ P 16 → False
def C1252 (P : Nat → Prop) : Prop := P 329 → P 309 → P 30 → False
def C1254 (P : Nat → Prop) : Prop := P 329 → P 289 → P 30 → False
def C1255 (P : Nat → Prop) : Prop := P 329 → P 269 → P 14 → False
def C1256 (P : Nat → Prop) : Prop := P 329 → P 265 → P 12 → False
def C1257 (P : Nat → Prop) : Prop := P 329 → P 257 → P 15 → False
def C1259 (P : Nat → Prop) : Prop := P 329 → P 229 → P 26 → False
def C1261 (P : Nat → Prop) : Prop := P 329 → P 177 → P 9 → False
def C1262 (P : Nat → Prop) : Prop := P 329 → P 34 → ¬ P 18 → False
def C1263 (P : Nat → Prop) : Prop := P 329 → P 18 → ¬ P 16 → False
def C1264 (P : Nat → Prop) : Prop := P 328 → P 18 → ¬ P 16 → False
def C1265 (P : Nat → Prop) : Prop := P 328 → ¬ P 18 → ¬ P 19 → False
def C1266 (P : Nat → Prop) : Prop := P 327 → P 19 → P 18 → False
def C1267 (P : Nat → Prop) : Prop := P 327 → ¬ P 16 → ¬ P 19 → False
def C1268 (P : Nat → Prop) : Prop := P 326 → P 34 → ¬ P 17 → False
def C1270 (P : Nat → Prop) : Prop := P 326 → P 17 → ¬ P 16 → False
def C1271 (P : Nat → Prop) : Prop := P 325 → P 305 → P 30 → False
def C1273 (P : Nat → Prop) : Prop := P 325 → P 285 → P 30 → False
def C1274 (P : Nat → Prop) : Prop := P 325 → P 269 → P 30 → False
def C1275 (P : Nat → Prop) : Prop := P 325 → P 261 → P 30 → False
def C1277 (P : Nat → Prop) : Prop := P 325 → P 225 → P 26 → False
def C1278 (P : Nat → Prop) : Prop := P 325 → P 205 → P 26 → False
def C1279 (P : Nat → Prop) : Prop := P 325 → P 197 → P 8 → False
def C1280 (P : Nat → Prop) : Prop := P 325 → P 181 → P 19 → False
def C1282 (P : Nat → Prop) : Prop := P 325 → P 34 → ¬ P 17 → False
def C1284 (P : Nat → Prop) : Prop := P 325 → P 17 → ¬ P 16 → False
def C1285 (P : Nat → Prop) : Prop := P 324 → P 250 → ¬ P 31 → False
def C1286 (P : Nat → Prop) : Prop := P 324 → P 17 → ¬ P 16 → False
def C1287 (P : Nat → Prop) : Prop := P 324 → ¬ P 17 → ¬ P 19 → False
def C1288 (P : Nat → Prop) : Prop := P 323 → P 19 → P 17 → False
def C1289 (P : Nat → Prop) : Prop := P 323 → ¬ P 16 → ¬ P 19 → False
def C1290 (P : Nat → Prop) : Prop := P 322 → P 34 → ¬ P 17 → False
def C1292 (P : Nat → Prop) : Prop := P 322 → P 17 → ¬ P 16 → False
def C1293 (P : Nat → Prop) : Prop := P 321 → P 309 → P 15 → False
def C1294 (P : Nat → Prop) : Prop := P 321 → P 305 → P 14 → False
def C1295 (P : Nat → Prop) : Prop := P 321 → P 297 → P 12 → False
def C1296 (P : Nat → Prop) : Prop := P 321 → P 285 → P 30 → False
def C1297 (P : Nat → Prop) : Prop := P 321 → P 281 → P 17 → False
def C1298 (P : Nat → Prop) : Prop := P 321 → P 261 → P 18 → False
def C1299 (P : Nat → Prop) : Prop := P 321 → P 225 → P 8 → False
def C1300 (P : Nat → Prop) : Prop := P 321 → P 217 → P 7 → False
def C1301 (P : Nat → Prop) : Prop := P 321 → P 205 → P 26 → False
def C1302 (P : Nat → Prop) : Prop := P 321 → P 201 → P 17 → False
def C1303 (P : Nat → Prop) : Prop := P 321 → P 181 → P 18 → False
def C1304 (P : Nat → Prop) : Prop := P 321 → P 34 → ¬ P 17 → False
def C1306 (P : Nat → Prop) : Prop := P 321 → P 17 → ¬ P 16 → False
def C1307 (P : Nat → Prop) : Prop := P 320 → P 102 → ¬ P 31 → False
def C1308 (P : Nat → Prop) : Prop := P 320 → P 17 → ¬ P 16 → False
def C1309 (P : Nat → Prop) : Prop := P 320 → ¬ P 17 → ¬ P 18 → False
def C1310 (P : Nat → Prop) : Prop := P 319 → P 18 → P 17 → False
def C1311 (P : Nat → Prop) : Prop := P 319 → ¬ P 16 → ¬ P 18 → False
def C1313 (P : Nat → Prop) : Prop := P 318 → P 18 → ¬ P 16 → False
def C1314 (P : Nat → Prop) : Prop := P 318 → P 17 → ¬ P 16 → False
def C1317 (P : Nat → Prop) : Prop := P 317 → P 305 → P 273 → False
def C1319 (P : Nat → Prop) : Prop := P 317 → P 301 → P 12 → False
def C1321 (P : Nat → Prop) : Prop := P 317 → P 297 → P 12 → False
def C1324 (P : Nat → Prop) : Prop := P 317 → P 205 → P 193 → False
def C1327 (P : Nat → Prop) : Prop := P 317 → P 18 → ¬ P 16 → False
def C1328 (P : Nat → Prop) : Prop := P 317 → P 17 → ¬ P 16 → False
def C1329 (P : Nat → Prop) : Prop := P 316 → P 300 → ¬ P 17 → False
def C1330 (P : Nat → Prop) : Prop := P 316 → P 296 → ¬ P 11 → False
def C1331 (P : Nat → Prop) : Prop := P 316 → P 17 → ¬ P 16 → False
def C1332 (P : Nat → Prop) : Prop := P 316 → ¬ P 17 → ¬ P 18 → False
def C1333 (P : Nat → Prop) : Prop := P 315 → P 258 → P 15 → False
def C1334 (P : Nat → Prop) : Prop := P 315 → P 18 → P 17 → False
def C1335 (P : Nat → Prop) : Prop := P 315 → ¬ P 16 → ¬ P 18 → False
def C1338 (P : Nat → Prop) : Prop := P 314 → P 62 → ¬ P 31 → False
def C1339 (P : Nat → Prop) : Prop := P 314 → P 33 → ¬ P 15 → False
def C1340 (P : Nat → Prop) : Prop := P 314 → P 30 → ¬ P 11 → False
def C1342 (P : Nat → Prop) : Prop := P 313 → P 293 → P 31 → False
def C1343 (P : Nat → Prop) : Prop := P 313 → P 265 → P 33 → False
def C1345 (P : Nat → Prop) : Prop := P 313 → P 249 → P 31 → False
def C1347 (P : Nat → Prop) : Prop := P 313 → P 233 → P 24 → False
def C1348 (P : Nat → Prop) : Prop := P 313 → P 165 → P 24 → False
def C1349 (P : Nat → Prop) : Prop := P 313 → P 111 → ¬ P 9 → False
def C1350 (P : Nat → Prop) : Prop := P 313 → P 97 → P 9 → False
def C1351 (P : Nat → Prop) : Prop := P 313 → P 33 → ¬ P 15 → False
def C1352 (P : Nat → Prop) : Prop := P 312 → P 33 → P 14 → False
def C1353 (P : Nat → Prop) : Prop := P 312 → P 15 → ¬ P 14 → False
def C1354 (P : Nat → Prop) : Prop := P 312 → ¬ P 15 → ¬ P 19 → False
def C1355 (P : Nat → Prop) : Prop := P 311 → P 19 → P 15 → False
def C1357 (P : Nat → Prop) : Prop := P 311 → ¬ P 14 → ¬ P 19 → False
def C1358 (P : Nat → Prop) : Prop := P 310 → P 33 → ¬ P 15 → False
def C1359 (P : Nat → Prop) : Prop := P 310 → P 15 → ¬ P 13 → False
def C1365 (P : Nat → Prop) : Prop := P 309 → P 33 → ¬ P 15 → False
def C1366 (P : Nat → Prop) : Prop := P 309 → P 15 → ¬ P 13 → False
def C1367 (P : Nat → Prop) : Prop := P 308 → P 15 → ¬ P 13 → False
def C1368 (P : Nat → Prop) : Prop := P 308 → ¬ P 15 → ¬ P 19 → False
def C1369 (P : Nat → Prop) : Prop := P 307 → P 19 → P 15 → False
def C1370 (P : Nat → Prop) : Prop := P 307 → ¬ P 13 → ¬ P 19 → False
def C1371 (P : Nat → Prop) : Prop := P 306 → P 146 → ¬ P 23 → False
def C1372 (P : Nat → Prop) : Prop := P 306 → P 33 → ¬ P 14 → False
def C1373 (P : Nat → Prop) : Prop := P 306 → P 19 → ¬ P 13 → False
def C1377 (P : Nat → Prop) : Prop := P 305 → P 265 → P 19 → False
def C1380 (P : Nat → Prop) : Prop := P 305 → P 121 → P 19 → False
def C1382 (P : Nat → Prop) : Prop := P 305 → P 107 → ¬ P 8 → False
def C1384 (P : Nat → Prop) : Prop := P 305 → P 33 → ¬ P 14 → False
def C1385 (P : Nat → Prop) : Prop := P 305 → P 19 → ¬ P 13 → False
def C1387 (P : Nat → Prop) : Prop := P 304 → P 250 → ¬ P 31 → False
def C1388 (P : Nat → Prop) : Prop := P 304 → P 14 → ¬ P 13 → False
def C1389 (P : Nat → Prop) : Prop := P 304 → ¬ P 14 → ¬ P 19 → False
def C1390 (P : Nat → Prop) : Prop := P 303 → P 19 → P 14 → False
def C1391 (P : Nat → Prop) : Prop := P 303 → ¬ P 13 → ¬ P 19 → False
def C1392 (P : Nat → Prop) : Prop := P 302 → P 146 → ¬ P 23 → False
def C1393 (P : Nat → Prop) : Prop := P 302 → P 33 → ¬ P 14 → False
def C1394 (P : Nat → Prop) : Prop := P 302 → P 15 → ¬ P 13 → False
def C1396 (P : Nat → Prop) : Prop := P 301 → P 285 → P 14 → False
def C1397 (P : Nat → Prop) : Prop := P 301 → P 281 → P 30 → False
def C1398 (P : Nat → Prop) : Prop := P 301 → P 265 → P 15 → False
def C1405 (P : Nat → Prop) : Prop := P 301 → P 121 → P 15 → False
def C1406 (P : Nat → Prop) : Prop := P 301 → P 33 → ¬ P 14 → False
def C1407 (P : Nat → Prop) : Prop := P 301 → P 15 → ¬ P 13 → False
def C1409 (P : Nat → Prop) : Prop := P 300 → P 166 → ¬ P 27 → False
def C1410 (P : Nat → Prop) : Prop := P 300 → P 14 → ¬ P 13 → False
def C1411 (P : Nat → Prop) : Prop := P 300 → ¬ P 14 → ¬ P 15 → False
def C1412 (P : Nat → Prop) : Prop := P 299 → P 15 → P 14 → False
def C1413 (P : Nat → Prop) : Prop := P 299 → ¬ P 13 → ¬ P 15 → False
def C1415 (P : Nat → Prop) : Prop := P 298 → P 218 → ¬ P 3 → False
def C1416 (P : Nat → Prop) : Prop := P 298 → P 15 → ¬ P 13 → False
def C1418 (P : Nat → Prop) : Prop := P 297 → P 281 → P 273 → False
def C1420 (P : Nat → Prop) : Prop := P 297 → P 277 → P 16 → False
def C1424 (P : Nat → Prop) : Prop := P 297 → P 34 → ¬ P 31 → False
def C1425 (P : Nat → Prop) : Prop := P 297 → P 15 → ¬ P 13 → False
def C1427 (P : Nat → Prop) : Prop := P 296 → P 14 → ¬ P 13 → False
def C1428 (P : Nat → Prop) : Prop := P 296 → ¬ P 14 → ¬ P 15 → False
def C1429 (P : Nat → Prop) : Prop := P 295 → P 118 → P 9 → False
def C1430 (P : Nat → Prop) : Prop := P 295 → P 15 → P 14 → False
def C1431 (P : Nat → Prop) : Prop := P 295 → ¬ P 13 → ¬ P 15 → False
def C1432 (P : Nat → Prop) : Prop := P 294 → P 273 → P 19 → False
def C1433 (P : Nat → Prop) : Prop := P 294 → P 32 → ¬ P 15 → False
def C1434 (P : Nat → Prop) : Prop := P 293 → P 273 → P 19 → False
def C1437 (P : Nat → Prop) : Prop := P 293 → P 32 → ¬ P 15 → False
def C1438 (P : Nat → Prop) : Prop := P 292 → P 32 → P 12 → False
def C1439 (P : Nat → Prop) : Prop := P 292 → ¬ P 15 → ¬ P 18 → False
def C1440 (P : Nat → Prop) : Prop := P 291 → P 18 → P 12 → False
def C1441 (P : Nat → Prop) : Prop := P 291 → ¬ P 12 → ¬ P 18 → False
def C1442 (P : Nat → Prop) : Prop := P 290 → P 32 → ¬ P 15 → False
def C1443 (P : Nat → Prop) : Prop := P 290 → P 15 → ¬ P 11 → False
def C1444 (P : Nat → Prop) : Prop := P 289 → P 273 → P 19 → False
def C1446 (P : Nat → Prop) : Prop := P 289 → P 32 → ¬ P 15 → False
def C1448 (P : Nat → Prop) : Prop := P 288 → P 15 → ¬ P 11 → False
def C1449 (P : Nat → Prop) : Prop := P 288 → ¬ P 15 → ¬ P 18 → False
def C1450 (P : Nat → Prop) : Prop := P 287 → P 18 → P 15 → False
def C1451 (P : Nat → Prop) : Prop := P 287 → ¬ P 11 → ¬ P 18 → False
def C1452 (P : Nat → Prop) : Prop := P 286 → P 32 → ¬ P 12 → False
def C1453 (P : Nat → Prop) : Prop := P 286 → P 12 → ¬ P 11 → False
def C1454 (P : Nat → Prop) : Prop := P 285 → P 32 → ¬ P 12 → False
def C1455 (P : Nat → Prop) : Prop := P 285 → P 12 → ¬ P 11 → False
def C1456 (P : Nat → Prop) : Prop := P 284 → P 12 → ¬ P 11 → False
def C1457 (P : Nat → Prop) : Prop := P 284 → ¬ P 12 → ¬ P 18 → False
def C1458 (P : Nat → Prop) : Prop := P 283 → P 18 → P 12 → False
def C1459 (P : Nat → Prop) : Prop := P 283 → ¬ P 11 → ¬ P 18 → False
def C1460 (P : Nat → Prop) : Prop := P 282 → P 198 → ¬ P 3 → False
def C1461 (P : Nat → Prop) : Prop := P 282 → P 32 → ¬ P 12 → False
def C1462 (P : Nat → Prop) : Prop := P 282 → P 12 → ¬ P 11 → False
def C1465 (P : Nat → Prop) : Prop := P 281 → P 32 → ¬ P 12 → False
def C1466 (P : Nat → Prop) : Prop := P 281 → P 12 → ¬ P 11 → False
def C1467 (P : Nat → Prop) : Prop := P 280 → P 12 → ¬ P 11 → False
def C1468 (P : Nat → Prop) : Prop := P 280 → ¬ P 12 → ¬ P 15 → False
def C1469 (P : Nat → Prop) : Prop := P 279 → P 15 → P 12 → False
def C1470 (P : Nat → Prop) : Prop := P 279 → ¬ P 11 → ¬ P 15 → False
def C1472 (P : Nat → Prop) : Prop := P 278 → P 198 → ¬ P 3 → False
def C1473 (P : Nat → Prop) : Prop := P 278 → P 12 → ¬ P 11 → False
def C1477 (P : Nat → Prop) : Prop := P 277 → P 33 → ¬ P 30 → False
def C1478 (P : Nat → Prop) : Prop := P 277 → P 12 → ¬ P 11 → False
def C1479 (P : Nat → Prop) : Prop := P 276 → P 12 → ¬ P 11 → False
def C1480 (P : Nat → Prop) : Prop := P 276 → ¬ P 12 → ¬ P 15 → False
def C1481 (P : Nat → Prop) : Prop := P 275 → P 15 → P 12 → False
def C1482 (P : Nat → Prop) : Prop := P 275 → ¬ P 11 → ¬ P 15 → False
def C1483 (P : Nat → Prop) : Prop := P 274 → P 82 → ¬ P 31 → False
def C1484 (P : Nat → Prop) : Prop := P 274 → P 62 → ¬ P 7 → False
def C1485 (P : Nat → Prop) : Prop := P 274 → P 46 → ¬ P 22 → False
def C1486 (P : Nat → Prop) : Prop := P 274 → P 38 → ¬ P 8 → False
def C1487 (P : Nat → Prop) : Prop := P 274 → P 31 → ¬ P 14 → False
def C1488 (P : Nat → Prop) : Prop := P 274 → P 30 → ¬ P 13 → False
def C1491 (P : Nat → Prop) : Prop := P 274 → P 13 → ¬ P 11 → False
def C1492 (P : Nat → Prop) : Prop := P 273 → P 249 → P 19 → False
def C1494 (P : Nat → Prop) : Prop := P 273 → P 193 → P 22 → False
def C1496 (P : Nat → Prop) : Prop := P 273 → P 133 → P 22 → False
def C1497 (P : Nat → Prop) : Prop := P 273 → P 91 → ¬ P 8 → False
def C1498 (P : Nat → Prop) : Prop := P 273 → P 71 → ¬ P 7 → False
def C1499 (P : Nat → Prop) : Prop := P 273 → P 71 → ¬ P 8 → False
def C1500 (P : Nat → Prop) : Prop := P 273 → P 51 → ¬ P 7 → False
def C1501 (P : Nat → Prop) : Prop := P 273 → P 37 → P 8 → False
def C1502 (P : Nat → Prop) : Prop := P 273 → P 31 → ¬ P 14 → False
def C1503 (P : Nat → Prop) : Prop := P 272 → P 31 → P 12 → False
def C1504 (P : Nat → Prop) : Prop := P 272 → ¬ P 14 → ¬ P 17 → False
def C1505 (P : Nat → Prop) : Prop := P 271 → P 17 → P 12 → False
def C1506 (P : Nat → Prop) : Prop := P 271 → ¬ P 12 → ¬ P 17 → False
def C1507 (P : Nat → Prop) : Prop := P 270 → P 78 → ¬ P 8 → False
def C1508 (P : Nat → Prop) : Prop := P 270 → P 62 → P 19 → False
def C1509 (P : Nat → Prop) : Prop := P 270 → P 31 → ¬ P 14 → False
def C1510 (P : Nat → Prop) : Prop := P 270 → P 14 → ¬ P 10 → False
def C1511 (P : Nat → Prop) : Prop := P 269 → P 253 → P 19 → False
def C1512 (P : Nat → Prop) : Prop := P 269 → P 249 → P 19 → False
def C1513 (P : Nat → Prop) : Prop := P 269 → P 91 → P 9 → False
def C1515 (P : Nat → Prop) : Prop := P 269 → P 31 → ¬ P 14 → False
def C1516 (P : Nat → Prop) : Prop := P 269 → P 14 → ¬ P 10 → False
def C1517 (P : Nat → Prop) : Prop := P 268 → P 14 → ¬ P 10 → False
def C1518 (P : Nat → Prop) : Prop := P 268 → ¬ P 14 → ¬ P 17 → False
def C1519 (P : Nat → Prop) : Prop := P 267 → P 17 → P 14 → False
def C1520 (P : Nat → Prop) : Prop := P 267 → ¬ P 10 → ¬ P 17 → False
def C1521 (P : Nat → Prop) : Prop := P 266 → P 82 → ¬ P 17 → False
def C1522 (P : Nat → Prop) : Prop := P 266 → P 31 → ¬ P 12 → False
def C1523 (P : Nat → Prop) : Prop := P 266 → P 12 → ¬ P 10 → False
def C1526 (P : Nat → Prop) : Prop := P 265 → P 81 → P 17 → False
def C1527 (P : Nat → Prop) : Prop := P 265 → P 31 → ¬ P 12 → False
def C1528 (P : Nat → Prop) : Prop := P 265 → P 12 → ¬ P 10 → False
def C1529 (P : Nat → Prop) : Prop := P 264 → P 12 → ¬ P 10 → False
def C1530 (P : Nat → Prop) : Prop := P 264 → ¬ P 12 → ¬ P 17 → False
def C1531 (P : Nat → Prop) : Prop := P 263 → P 17 → P 12 → False
def C1532 (P : Nat → Prop) : Prop := P 263 → ¬ P 10 → ¬ P 17 → False
def C1533 (P : Nat → Prop) : Prop := P 262 → P 82 → ¬ P 14 → False
def C1534 (P : Nat → Prop) : Prop := P 262 → P 31 → ¬ P 12 → False
def C1535 (P : Nat → Prop) : Prop := P 262 → P 12 → ¬ P 10 → False
def C1537 (P : Nat → Prop) : Prop := P 261 → P 81 → P 14 → False
def C1538 (P : Nat → Prop) : Prop := P 261 → P 31 → ¬ P 12 → False
def C1539 (P : Nat → Prop) : Prop := P 261 → P 12 → ¬ P 10 → False
def C1540 (P : Nat → Prop) : Prop := P 260 → P 12 → ¬ P 10 → False
def C1541 (P : Nat → Prop) : Prop := P 260 → ¬ P 12 → ¬ P 14 → False
def C1542 (P : Nat → Prop) : Prop := P 259 → P 14 → P 12 → False
def C1543 (P : Nat → Prop) : Prop := P 259 → ¬ P 10 → ¬ P 14 → False
def C1544 (P : Nat → Prop) : Prop := P 258 → P 238 → P 15 → False
def C1545 (P : Nat → Prop) : Prop := P 258 → P 238 → ¬ P 15 → False
def C1547 (P : Nat → Prop) : Prop := P 258 → P 190 → P 134 → False
def C1548 (P : Nat → Prop) : Prop := P 258 → P 186 → P 74 → False
def C1549 (P : Nat → Prop) : Prop := P 258 → P 178 → ¬ P 3 → False
def C1550 (P : Nat → Prop) : Prop := P 258 → P 126 → P 74 → False
def C1551 (P : Nat → Prop) : Prop := P 258 → P 12 → ¬ P 10 → False
def C1552 (P : Nat → Prop) : Prop := P 257 → P 238 → P 15 → False
def C1553 (P : Nat → Prop) : Prop := P 257 → P 238 → ¬ P 15 → False
def C1554 (P : Nat → Prop) : Prop := P 257 → P 237 → P 15 → False
def C1555 (P : Nat → Prop) : Prop := P 257 → P 237 → ¬ P 15 → False
def C1558 (P : Nat → Prop) : Prop := P 257 → P 178 → ¬ P 3 → False
def C1561 (P : Nat → Prop) : Prop := P 257 → P 32 → ¬ P 30 → False
def C1562 (P : Nat → Prop) : Prop := P 257 → P 12 → ¬ P 10 → False
def C1563 (P : Nat → Prop) : Prop := P 256 → P 12 → ¬ P 10 → False
def C1564 (P : Nat → Prop) : Prop := P 256 → ¬ P 12 → ¬ P 14 → False
def C1565 (P : Nat → Prop) : Prop := P 255 → P 14 → P 12 → False
def C1566 (P : Nat → Prop) : Prop := P 255 → ¬ P 10 → ¬ P 14 → False
def C1567 (P : Nat → Prop) : Prop := P 254 → P 82 → ¬ P 8 → False
def C1568 (P : Nat → Prop) : Prop := P 254 → P 62 → ¬ P 30 → False
def C1570 (P : Nat → Prop) : Prop := P 254 → P 46 → ¬ P 21 → False
def C1571 (P : Nat → Prop) : Prop := P 254 → P 38 → ¬ P 7 → False
def C1572 (P : Nat → Prop) : Prop := P 254 → P 30 → ¬ P 13 → False
def C1574 (P : Nat → Prop) : Prop := P 253 → P 81 → P 19 → False
def C1578 (P : Nat → Prop) : Prop := P 253 → P 45 → P 21 → False
def C1579 (P : Nat → Prop) : Prop := P 253 → P 37 → P 7 → False
def C1580 (P : Nat → Prop) : Prop := P 253 → P 30 → ¬ P 13 → False
def C1581 (P : Nat → Prop) : Prop := P 252 → P 30 → P 11 → False
def C1582 (P : Nat → Prop) : Prop := P 252 → ¬ P 13 → ¬ P 16 → False
def C1583 (P : Nat → Prop) : Prop := P 251 → P 16 → P 11 → False
def C1584 (P : Nat → Prop) : Prop := P 251 → ¬ P 11 → ¬ P 16 → False
def C1585 (P : Nat → Prop) : Prop := P 250 → P 82 → ¬ P 9 → False
def C1587 (P : Nat → Prop) : Prop := P 250 → P 66 → ¬ P 20 → False
def C1588 (P : Nat → Prop) : Prop := P 250 → P 58 → ¬ P 7 → False
def C1589 (P : Nat → Prop) : Prop := P 250 → P 30 → ¬ P 13 → False
def C1590 (P : Nat → Prop) : Prop := P 250 → P 13 → ¬ P 10 → False
def C1592 (P : Nat → Prop) : Prop := P 249 → P 81 → P 19 → False
def C1593 (P : Nat → Prop) : Prop := P 249 → P 65 → P 20 → False
def C1594 (P : Nat → Prop) : Prop := P 249 → P 57 → P 7 → False
def C1595 (P : Nat → Prop) : Prop := P 249 → P 30 → ¬ P 13 → False
def C1596 (P : Nat → Prop) : Prop := P 249 → P 13 → ¬ P 10 → False
def C1597 (P : Nat → Prop) : Prop := P 248 → P 13 → ¬ P 10 → False
def C1598 (P : Nat → Prop) : Prop := P 248 → ¬ P 13 → ¬ P 16 → False
def C1599 (P : Nat → Prop) : Prop := P 247 → P 16 → P 13 → False
def C1600 (P : Nat → Prop) : Prop := P 247 → ¬ P 10 → ¬ P 16 → False
def C1602 (P : Nat → Prop) : Prop := P 246 → P 106 → ¬ P 20 → False
def C1603 (P : Nat → Prop) : Prop := P 246 → P 98 → ¬ P 5 → False
def C1604 (P : Nat → Prop) : Prop := P 246 → P 62 → ¬ P 16 → False
def C1605 (P : Nat → Prop) : Prop := P 246 → P 30 → ¬ P 11 → False
def C1606 (P : Nat → Prop) : Prop := P 246 → P 11 → ¬ P 10 → False
def C1609 (P : Nat → Prop) : Prop := P 245 → P 131 → P 9 → False
def C1610 (P : Nat → Prop) : Prop := P 245 → P 105 → P 20 → False
def C1612 (P : Nat → Prop) : Prop := P 245 → P 61 → P 20 → False
def C1614 (P : Nat → Prop) : Prop := P 245 → P 47 → ¬ P 5 → False
def C1615 (P : Nat → Prop) : Prop := P 245 → P 30 → ¬ P 11 → False
def C1616 (P : Nat → Prop) : Prop := P 245 → P 11 → ¬ P 10 → False
def C1617 (P : Nat → Prop) : Prop := P 244 → P 11 → ¬ P 10 → False
def C1618 (P : Nat → Prop) : Prop := P 244 → ¬ P 11 → ¬ P 16 → False
def C1619 (P : Nat → Prop) : Prop := P 243 → P 16 → P 11 → False
def C1620 (P : Nat → Prop) : Prop := P 243 → ¬ P 10 → ¬ P 16 → False
def C1622 (P : Nat → Prop) : Prop := P 242 → P 106 → ¬ P 20 → False
def C1623 (P : Nat → Prop) : Prop := P 242 → P 102 → ¬ P 11 → False
def C1624 (P : Nat → Prop) : Prop := P 242 → P 66 → ¬ P 20 → False
def C1625 (P : Nat → Prop) : Prop := P 242 → P 62 → ¬ P 13 → False
def C1626 (P : Nat → Prop) : Prop := P 242 → P 30 → ¬ P 11 → False
def C1627 (P : Nat → Prop) : Prop := P 242 → P 11 → ¬ P 10 → False
def C1629 (P : Nat → Prop) : Prop := P 241 → P 157 → P 4 → False
def C1631 (P : Nat → Prop) : Prop := P 241 → P 105 → P 20 → False
def C1636 (P : Nat → Prop) : Prop := P 241 → P 61 → P 13 → False
def C1637 (P : Nat → Prop) : Prop := P 241 → P 43 → ¬ P 2 → False
def C1638 (P : Nat → Prop) : Prop := P 241 → P 30 → ¬ P 11 → False
def C1639 (P : Nat → Prop) : Prop := P 241 → P 11 → ¬ P 10 → False
def C1640 (P : Nat → Prop) : Prop := P 240 → P 11 → ¬ P 10 → False
def C1641 (P : Nat → Prop) : Prop := P 240 → ¬ P 11 → ¬ P 13 → False
def C1642 (P : Nat → Prop) : Prop := P 239 → P 13 → P 11 → False
def C1643 (P : Nat → Prop) : Prop := P 239 → ¬ P 10 → ¬ P 13 → False
def C1646 (P : Nat → Prop) : Prop := P 238 → P 158 → ¬ P 2 → False
def C1648 (P : Nat → Prop) : Prop := P 238 → P 106 → P 94 → False
def C1649 (P : Nat → Prop) : Prop := P 238 → P 106 → P 74 → False
def C1650 (P : Nat → Prop) : Prop := P 238 → P 11 → ¬ P 10 → False
def C1657 (P : Nat → Prop) : Prop := P 237 → P 158 → ¬ P 2 → False
def C1658 (P : Nat → Prop) : Prop := P 237 → P 157 → P 2 → False
def C1659 (P : Nat → Prop) : Prop := P 237 → P 157 → ¬ P 2 → False
def C1660 (P : Nat → Prop) : Prop := P 237 → P 105 → P 93 → False
def C1661 (P : Nat → Prop) : Prop := P 237 → P 105 → P 73 → False
def C1662 (P : Nat → Prop) : Prop := P 237 → P 104 → P 72 → False
def C1664 (P : Nat → Prop) : Prop := P 237 → P 64 → P 48 → False
def C1665 (P : Nat → Prop) : Prop := P 237 → P 11 → ¬ P 10 → False
def C1666 (P : Nat → Prop) : Prop := P 236 → P 11 → ¬ P 10 → False
def C1667 (P : Nat → Prop) : Prop := P 236 → ¬ P 11 → ¬ P 13 → False
def C1668 (P : Nat → Prop) : Prop := P 235 → P 13 → P 11 → False
def C1669 (P : Nat → Prop) : Prop := P 235 → ¬ P 10 → ¬ P 13 → False
def C1670 (P : Nat → Prop) : Prop := P 234 → P 29 → ¬ P 9 → False
def C1671 (P : Nat → Prop) : Prop := P 234 → P 23 → ¬ P 2 → False
def C1675 (P : Nat → Prop) : Prop := P 233 → P 185 → P 29 → False
def C1677 (P : Nat → Prop) : Prop := P 233 → P 29 → ¬ P 9 → False
def C1679 (P : Nat → Prop) : Prop := P 232 → P 29 → P 8 → False
def C1680 (P : Nat → Prop) : Prop := P 232 → ¬ P 9 → ¬ P 19 → False
def C1683 (P : Nat → Prop) : Prop := P 231 → P 19 → P 8 → False
def C1684 (P : Nat → Prop) : Prop := P 231 → ¬ P 8 → ¬ P 19 → False
def C1685 (P : Nat → Prop) : Prop := P 230 → P 29 → ¬ P 9 → False
def C1686 (P : Nat → Prop) : Prop := P 230 → P 19 → ¬ P 7 → False
def C1687 (P : Nat → Prop) : Prop := P 230 → P 9 → ¬ P 7 → False
def C1688 (P : Nat → Prop) : Prop := P 229 → P 29 → ¬ P 9 → False
def C1689 (P : Nat → Prop) : Prop := P 229 → P 19 → ¬ P 7 → False
def C1690 (P : Nat → Prop) : Prop := P 229 → P 9 → ¬ P 7 → False
def C1693 (P : Nat → Prop) : Prop := P 228 → P 9 → ¬ P 7 → False
def C1694 (P : Nat → Prop) : Prop := P 228 → ¬ P 9 → ¬ P 19 → False
def C1695 (P : Nat → Prop) : Prop := P 227 → P 19 → P 9 → False
def C1696 (P : Nat → Prop) : Prop := P 227 → ¬ P 7 → ¬ P 19 → False
def C1697 (P : Nat → Prop) : Prop := P 226 → P 29 → ¬ P 8 → False
def C1698 (P : Nat → Prop) : Prop := P 226 → P 19 → ¬ P 7 → False
def C1700 (P : Nat → Prop) : Prop := P 225 → P 185 → P 19 → False
def C1701 (P : Nat → Prop) : Prop := P 225 → P 29 → ¬ P 8 → False
def C1702 (P : Nat → Prop) : Prop := P 225 → P 19 → ¬ P 7 → False
def C1704 (P : Nat → Prop) : Prop := P 224 → P 8 → ¬ P 7 → False
def C1705 (P : Nat → Prop) : Prop := P 224 → ¬ P 8 → ¬ P 19 → False
def C1709 (P : Nat → Prop) : Prop := P 223 → P 19 → P 8 → False
def C1710 (P : Nat → Prop) : Prop := P 223 → ¬ P 7 → ¬ P 19 → False
def C1711 (P : Nat → Prop) : Prop := P 222 → P 29 → ¬ P 8 → False
def C1712 (P : Nat → Prop) : Prop := P 222 → P 8 → ¬ P 7 → False
def C1715 (P : Nat → Prop) : Prop := P 221 → P 185 → P 9 → False
def C1716 (P : Nat → Prop) : Prop := P 221 → P 29 → ¬ P 8 → False
def C1717 (P : Nat → Prop) : Prop := P 221 → P 8 → ¬ P 7 → False
def C1718 (P : Nat → Prop) : Prop := P 220 → P 8 → ¬ P 7 → False
def C1719 (P : Nat → Prop) : Prop := P 220 → ¬ P 8 → ¬ P 9 → False
def C1720 (P : Nat → Prop) : Prop := P 219 → P 9 → P 8 → False
def C1721 (P : Nat → Prop) : Prop := P 219 → ¬ P 7 → ¬ P 9 → False
def C1724 (P : Nat → Prop) : Prop := P 218 → P 8 → ¬ P 7 → False
def C1727 (P : Nat → Prop) : Prop := P 217 → P 33 → ¬ P 24 → False
def C1729 (P : Nat → Prop) : Prop := P 217 → P 8 → ¬ P 7 → False
def C1730 (P : Nat → Prop) : Prop := P 216 → P 8 → ¬ P 7 → False
def C1731 (P : Nat → Prop) : Prop := P 216 → ¬ P 8 → ¬ P 9 → False
def C1732 (P : Nat → Prop) : Prop := P 215 → P 9 → P 8 → False
def C1733 (P : Nat → Prop) : Prop := P 215 → ¬ P 7 → ¬ P 9 → False
def C1735 (P : Nat → Prop) : Prop := P 214 → P 193 → P 19 → False
def C1736 (P : Nat → Prop) : Prop := P 214 → P 46 → P 19 → False
def C1737 (P : Nat → Prop) : Prop := P 214 → P 28 → ¬ P 9 → False
def C1741 (P : Nat → Prop) : Prop := P 213 → P 193 → P 19 → False
def C1742 (P : Nat → Prop) : Prop := P 213 → P 28 → ¬ P 9 → False
def C1747 (P : Nat → Prop) : Prop := P 212 → P 28 → P 6 → False
def C1749 (P : Nat → Prop) : Prop := P 212 → ¬ P 9 → ¬ P 18 → False
def C1752 (P : Nat → Prop) : Prop := P 211 → P 18 → P 6 → False
def C1753 (P : Nat → Prop) : Prop := P 211 → ¬ P 6 → ¬ P 18 → False
def C1754 (P : Nat → Prop) : Prop := P 210 → P 46 → P 19 → False
def C1755 (P : Nat → Prop) : Prop := P 210 → P 28 → ¬ P 9 → False
def C1757 (P : Nat → Prop) : Prop := P 210 → P 9 → ¬ P 5 → False
def C1758 (P : Nat → Prop) : Prop := P 209 → P 193 → P 19 → False
def C1759 (P : Nat → Prop) : Prop := P 209 → P 28 → ¬ P 9 → False
def C1765 (P : Nat → Prop) : Prop := P 208 → P 9 → ¬ P 5 → False
def C1766 (P : Nat → Prop) : Prop := P 208 → ¬ P 9 → ¬ P 18 → False
def C1770 (P : Nat → Prop) : Prop := P 207 → P 18 → P 9 → False
def C1771 (P : Nat → Prop) : Prop := P 207 → ¬ P 5 → ¬ P 18 → False
def C1772 (P : Nat → Prop) : Prop := P 206 → P 28 → ¬ P 6 → False
def C1773 (P : Nat → Prop) : Prop := P 206 → P 18 → ¬ P 5 → False
def C1775 (P : Nat → Prop) : Prop := P 205 → P 28 → ¬ P 6 → False
def C1776 (P : Nat → Prop) : Prop := P 205 → P 18 → ¬ P 5 → False
def C1779 (P : Nat → Prop) : Prop := P 204 → P 6 → ¬ P 5 → False
def C1780 (P : Nat → Prop) : Prop := P 204 → ¬ P 6 → ¬ P 18 → False
def C1783 (P : Nat → Prop) : Prop := P 203 → P 18 → P 6 → False
def C1784 (P : Nat → Prop) : Prop := P 203 → ¬ P 5 → ¬ P 18 → False
def C1785 (P : Nat → Prop) : Prop := P 202 → P 28 → ¬ P 6 → False
def C1786 (P : Nat → Prop) : Prop := P 202 → P 9 → ¬ P 5 → False
def C1788 (P : Nat → Prop) : Prop := P 201 → P 28 → ¬ P 6 → False
def C1789 (P : Nat → Prop) : Prop := P 201 → P 9 → ¬ P 5 → False
def C1792 (P : Nat → Prop) : Prop := P 200 → P 6 → ¬ P 5 → False
def C1793 (P : Nat → Prop) : Prop := P 200 → ¬ P 6 → ¬ P 9 → False
def C1794 (P : Nat → Prop) : Prop := P 199 → P 9 → P 6 → False
def C1795 (P : Nat → Prop) : Prop := P 199 → ¬ P 5 → ¬ P 9 → False
def C1799 (P : Nat → Prop) : Prop := P 198 → P 9 → ¬ P 5 → False
def C1803 (P : Nat → Prop) : Prop := P 197 → P 32 → ¬ P 22 → False
def C1805 (P : Nat → Prop) : Prop := P 197 → P 9 → ¬ P 5 → False
def C1808 (P : Nat → Prop) : Prop := P 196 → P 6 → ¬ P 5 → False
def C1809 (P : Nat → Prop) : Prop := P 196 → ¬ P 6 → ¬ P 9 → False
def C1810 (P : Nat → Prop) : Prop := P 195 → P 9 → P 6 → False
def C1811 (P : Nat → Prop) : Prop := P 195 → ¬ P 5 → ¬ P 9 → False
def C1812 (P : Nat → Prop) : Prop := P 194 → P 134 → ¬ P 22 → False
def C1813 (P : Nat → Prop) : Prop := P 194 → P 86 → ¬ P 27 → False
def C1814 (P : Nat → Prop) : Prop := P 194 → P 66 → ¬ P 13 → False
def C1816 (P : Nat → Prop) : Prop := P 194 → P 27 → ¬ P 8 → False
def C1817 (P : Nat → Prop) : Prop := P 194 → P 20 → ¬ P 1 → False
def C1823 (P : Nat → Prop) : Prop := P 193 → P 169 → P 19 → False
def C1826 (P : Nat → Prop) : Prop := P 193 → P 27 → ¬ P 8 → False
def C1827 (P : Nat → Prop) : Prop := P 193 → P 17 → ¬ P 6 → False
def C1829 (P : Nat → Prop) : Prop := P 192 → P 27 → P 6 → False
def C1831 (P : Nat → Prop) : Prop := P 192 → ¬ P 8 → ¬ P 17 → False
def C1833 (P : Nat → Prop) : Prop := P 191 → P 103 → ¬ P 5 → False
def C1835 (P : Nat → Prop) : Prop := P 191 → P 83 → ¬ P 8 → False
def C1836 (P : Nat → Prop) : Prop := P 191 → P 17 → P 8 → False
def C1837 (P : Nat → Prop) : Prop := P 191 → P 17 → P 6 → False
def C1838 (P : Nat → Prop) : Prop := P 191 → ¬ P 6 → ¬ P 17 → False
def C1839 (P : Nat → Prop) : Prop := P 190 → P 170 → P 19 → False
def C1840 (P : Nat → Prop) : Prop := P 190 → P 66 → P 19 → False
def C1841 (P : Nat → Prop) : Prop := P 190 → P 27 → ¬ P 8 → False
def C1842 (P : Nat → Prop) : Prop := P 190 → P 17 → ¬ P 4 → False
def C1843 (P : Nat → Prop) : Prop := P 190 → P 8 → ¬ P 4 → False
def C1844 (P : Nat → Prop) : Prop := P 189 → P 173 → P 19 → False
def C1845 (P : Nat → Prop) : Prop := P 189 → P 169 → P 19 → False
def C1846 (P : Nat → Prop) : Prop := P 189 → P 27 → ¬ P 8 → False
def C1847 (P : Nat → Prop) : Prop := P 189 → P 17 → ¬ P 4 → False
def C1848 (P : Nat → Prop) : Prop := P 189 → P 8 → ¬ P 4 → False
def C1850 (P : Nat → Prop) : Prop := P 188 → P 64 → P 29 → False
def C1851 (P : Nat → Prop) : Prop := P 188 → P 44 → P 17 → False
def C1852 (P : Nat → Prop) : Prop := P 188 → P 8 → ¬ P 4 → False
def C1853 (P : Nat → Prop) : Prop := P 188 → ¬ P 8 → ¬ P 17 → False
def C1857 (P : Nat → Prop) : Prop := P 187 → P 87 → P 31 → False
def C1858 (P : Nat → Prop) : Prop := P 187 → P 17 → P 8 → False
def C1859 (P : Nat → Prop) : Prop := P 187 → ¬ P 4 → ¬ P 17 → False
def C1860 (P : Nat → Prop) : Prop := P 186 → P 86 → ¬ P 17 → False
def C1861 (P : Nat → Prop) : Prop := P 186 → P 27 → ¬ P 6 → False
def C1862 (P : Nat → Prop) : Prop := P 186 → P 17 → ¬ P 4 → False
def C1864 (P : Nat → Prop) : Prop := P 185 → P 165 → P 18 → False
def C1865 (P : Nat → Prop) : Prop := P 185 → P 27 → ¬ P 6 → False
def C1866 (P : Nat → Prop) : Prop := P 185 → P 17 → ¬ P 4 → False
def C1871 (P : Nat → Prop) : Prop := P 184 → P 6 → ¬ P 4 → False
def C1872 (P : Nat → Prop) : Prop := P 184 → ¬ P 6 → ¬ P 17 → False
def C1874 (P : Nat → Prop) : Prop := P 183 → P 103 → P 34 → False
def C1876 (P : Nat → Prop) : Prop := P 183 → P 87 → P 31 → False
def C1877 (P : Nat → Prop) : Prop := P 183 → P 83 → P 31 → False
def C1878 (P : Nat → Prop) : Prop := P 183 → P 17 → P 6 → False
def C1879 (P : Nat → Prop) : Prop := P 183 → ¬ P 4 → ¬ P 17 → False
def C1880 (P : Nat → Prop) : Prop := P 182 → P 86 → ¬ P 8 → False
def C1881 (P : Nat → Prop) : Prop := P 182 → P 82 → ¬ P 20 → False
def C1882 (P : Nat → Prop) : Prop := P 182 → P 27 → ¬ P 6 → False
def C1883 (P : Nat → Prop) : Prop := P 182 → P 8 → ¬ P 4 → False
def C1886 (P : Nat → Prop) : Prop := P 181 → P 27 → ¬ P 6 → False
def C1889 (P : Nat → Prop) : Prop := P 180 → P 6 → ¬ P 4 → False
def C1890 (P : Nat → Prop) : Prop := P 180 → ¬ P 6 → ¬ P 8 → False
def C1891 (P : Nat → Prop) : Prop := P 179 → P 8 → P 6 → False
def C1892 (P : Nat → Prop) : Prop := P 179 → ¬ P 4 → ¬ P 8 → False
def C1895 (P : Nat → Prop) : Prop := P 178 → P 118 → ¬ P 10 → False
def C1896 (P : Nat → Prop) : Prop := P 178 → P 17 → ¬ P 6 → False
def C1897 (P : Nat → Prop) : Prop := P 178 → P 8 → ¬ P 4 → False
def C1902 (P : Nat → Prop) : Prop := P 177 → P 118 → ¬ P 10 → False
def C1903 (P : Nat → Prop) : Prop := P 177 → P 31 → ¬ P 22 → False
def C1904 (P : Nat → Prop) : Prop := P 177 → P 17 → ¬ P 6 → False
def C1905 (P : Nat → Prop) : Prop := P 177 → P 8 → ¬ P 4 → False
def C1906 (P : Nat → Prop) : Prop := P 177 → P 6 → ¬ P 4 → False
def C1907 (P : Nat → Prop) : Prop := P 176 → P 6 → ¬ P 4 → False
def C1908 (P : Nat → Prop) : Prop := P 176 → ¬ P 6 → ¬ P 8 → False
def C1909 (P : Nat → Prop) : Prop := P 175 → P 8 → P 6 → False
def C1910 (P : Nat → Prop) : Prop := P 175 → ¬ P 4 → ¬ P 8 → False
def C1913 (P : Nat → Prop) : Prop := P 174 → P 66 → ¬ P 26 → False
def C1915 (P : Nat → Prop) : Prop := P 174 → P 26 → ¬ P 7 → False
def C1916 (P : Nat → Prop) : Prop := P 174 → P 20 → ¬ P 1 → False
def C1919 (P : Nat → Prop) : Prop := P 173 → P 85 → P 19 → False
def C1920 (P : Nat → Prop) : Prop := P 173 → P 65 → P 26 → False
def C1922 (P : Nat → Prop) : Prop := P 173 → P 26 → ¬ P 7 → False
def C1924 (P : Nat → Prop) : Prop := P 172 → P 26 → P 5 → False
def C1925 (P : Nat → Prop) : Prop := P 172 → ¬ P 7 → ¬ P 16 → False
def C1927 (P : Nat → Prop) : Prop := P 171 → P 16 → P 5 → False
def C1928 (P : Nat → Prop) : Prop := P 171 → ¬ P 5 → ¬ P 16 → False
def C1932 (P : Nat → Prop) : Prop := P 170 → P 70 → ¬ P 20 → False
def C1933 (P : Nat → Prop) : Prop := P 170 → P 26 → ¬ P 7 → False
def C1934 (P : Nat → Prop) : Prop := P 170 → P 16 → ¬ P 4 → False
def C1936 (P : Nat → Prop) : Prop := P 169 → P 85 → P 19 → False
def C1937 (P : Nat → Prop) : Prop := P 169 → P 69 → P 20 → False
def C1938 (P : Nat → Prop) : Prop := P 169 → P 26 → ¬ P 7 → False
def C1942 (P : Nat → Prop) : Prop := P 168 → P 7 → ¬ P 4 → False
def C1943 (P : Nat → Prop) : Prop := P 168 → ¬ P 7 → ¬ P 16 → False
def C1945 (P : Nat → Prop) : Prop := P 167 → P 16 → P 7 → False
def C1946 (P : Nat → Prop) : Prop := P 167 → ¬ P 4 → ¬ P 16 → False
def C1947 (P : Nat → Prop) : Prop := P 166 → P 70 → ¬ P 20 → False
def C1948 (P : Nat → Prop) : Prop := P 166 → P 66 → ¬ P 16 → False
def C1949 (P : Nat → Prop) : Prop := P 166 → P 26 → ¬ P 5 → False
def C1950 (P : Nat → Prop) : Prop := P 166 → P 16 → ¬ P 4 → False
def C1952 (P : Nat → Prop) : Prop := P 165 → P 69 → P 20 → False
def C1953 (P : Nat → Prop) : Prop := P 165 → P 65 → P 16 → False
def C1954 (P : Nat → Prop) : Prop := P 165 → P 26 → ¬ P 5 → False
def C1955 (P : Nat → Prop) : Prop := P 165 → P 16 → ¬ P 4 → False
def C1957 (P : Nat → Prop) : Prop := P 164 → P 5 → ¬ P 4 → False
def C1958 (P : Nat → Prop) : Prop := P 164 → ¬ P 5 → ¬ P 16 → False
def C1959 (P : Nat → Prop) : Prop := P 163 → P 16 → P 5 → False
def C1960 (P : Nat → Prop) : Prop := P 163 → ¬ P 4 → ¬ P 16 → False
def C1961 (P : Nat → Prop) : Prop := P 162 → P 102 → ¬ P 20 → False
def C1962 (P : Nat → Prop) : Prop := P 162 → P 66 → ¬ P 7 → False
def C1963 (P : Nat → Prop) : Prop := P 162 → P 26 → ¬ P 5 → False
def C1964 (P : Nat → Prop) : Prop := P 162 → P 5 → ¬ P 4 → False
def C1965 (P : Nat → Prop) : Prop := P 161 → P 65 → P 7 → False
def C1966 (P : Nat → Prop) : Prop := P 161 → P 26 → ¬ P 5 → False
def C1967 (P : Nat → Prop) : Prop := P 161 → P 5 → ¬ P 4 → False
def C1968 (P : Nat → Prop) : Prop := P 160 → P 5 → ¬ P 4 → False
def C1969 (P : Nat → Prop) : Prop := P 160 → ¬ P 5 → ¬ P 7 → False
def C1970 (P : Nat → Prop) : Prop := P 159 → P 7 → P 5 → False
def C1971 (P : Nat → Prop) : Prop := P 159 → ¬ P 4 → ¬ P 7 → False
def C1972 (P : Nat → Prop) : Prop := P 158 → P 102 → P 74 → False
def C1973 (P : Nat → Prop) : Prop := P 158 → P 98 → ¬ P 10 → False
def C1974 (P : Nat → Prop) : Prop := P 158 → P 58 → ¬ P 10 → False
def C1976 (P : Nat → Prop) : Prop := P 158 → P 5 → ¬ P 4 → False
def C1978 (P : Nat → Prop) : Prop := P 157 → P 97 → P 10 → False
def C1979 (P : Nat → Prop) : Prop := P 157 → P 30 → ¬ P 21 → False
def C1983 (P : Nat → Prop) : Prop := P 157 → P 5 → ¬ P 4 → False
def C1984 (P : Nat → Prop) : Prop := P 156 → P 5 → ¬ P 4 → False
def C1985 (P : Nat → Prop) : Prop := P 156 → ¬ P 5 → ¬ P 7 → False
def C1986 (P : Nat → Prop) : Prop := P 155 → P 7 → P 5 → False
def C1987 (P : Nat → Prop) : Prop := P 155 → ¬ P 4 → ¬ P 7 → False
def C1988 (P : Nat → Prop) : Prop := P 154 → P 94 → ¬ P 18 → False
def C1989 (P : Nat → Prop) : Prop := P 154 → P 74 → P 18 → False
def C1992 (P : Nat → Prop) : Prop := P 154 → P 25 → ¬ P 9 → False
def C1993 (P : Nat → Prop) : Prop := P 154 → P 15 → ¬ P 3 → False
def C1995 (P : Nat → Prop) : Prop := P 153 → P 93 → P 18 → False
def C1996 (P : Nat → Prop) : Prop := P 153 → P 25 → ¬ P 9 → False
def C1997 (P : Nat → Prop) : Prop := P 153 → P 15 → ¬ P 3 → False
def C2002 (P : Nat → Prop) : Prop := P 152 → P 48 → P 29 → False
def C2004 (P : Nat → Prop) : Prop := P 152 → ¬ P 9 → ¬ P 15 → False
def C2005 (P : Nat → Prop) : Prop := P 151 → P 103 → ¬ P 1 → False
def C2007 (P : Nat → Prop) : Prop := P 151 → P 15 → P 9 → False
def C2008 (P : Nat → Prop) : Prop := P 151 → ¬ P 3 → ¬ P 15 → False
def C2009 (P : Nat → Prop) : Prop := P 150 → P 94 → ¬ P 18 → False
def C2010 (P : Nat → Prop) : Prop := P 150 → P 74 → P 18 → False
def C2013 (P : Nat → Prop) : Prop := P 150 → P 25 → ¬ P 9 → False
def C2014 (P : Nat → Prop) : Prop := P 150 → P 15 → ¬ P 2 → False
def C2016 (P : Nat → Prop) : Prop := P 149 → P 93 → P 18 → False
def C2017 (P : Nat → Prop) : Prop := P 149 → P 25 → ¬ P 9 → False
def C2018 (P : Nat → Prop) : Prop := P 149 → P 15 → ¬ P 2 → False
def C2021 (P : Nat → Prop) : Prop := P 148 → P 72 → P 28 → False
def C2023 (P : Nat → Prop) : Prop := P 148 → ¬ P 9 → ¬ P 15 → False
def C2029 (P : Nat → Prop) : Prop := P 147 → P 15 → P 9 → False
def C2030 (P : Nat → Prop) : Prop := P 147 → ¬ P 2 → ¬ P 15 → False
def C2031 (P : Nat → Prop) : Prop := P 146 → P 25 → ¬ P 3 → False
def C2032 (P : Nat → Prop) : Prop := P 146 → P 15 → ¬ P 2 → False
def C2033 (P : Nat → Prop) : Prop := P 145 → P 25 → ¬ P 3 → False
def C2034 (P : Nat → Prop) : Prop := P 145 → P 15 → ¬ P 2 → False
def C2036 (P : Nat → Prop) : Prop := P 144 → P 84 → P 11 → False
def C2037 (P : Nat → Prop) : Prop := P 144 → ¬ P 3 → ¬ P 15 → False
def C2039 (P : Nat → Prop) : Prop := P 143 → P 103 → P 33 → False
def C2041 (P : Nat → Prop) : Prop := P 143 → ¬ P 2 → ¬ P 15 → False
def C2042 (P : Nat → Prop) : Prop := P 142 → P 122 → ¬ P 23 → False
def C2043 (P : Nat → Prop) : Prop := P 142 → P 25 → ¬ P 3 → False
def C2045 (P : Nat → Prop) : Prop := P 141 → P 121 → P 23 → False
def C2046 (P : Nat → Prop) : Prop := P 141 → P 25 → ¬ P 3 → False
def C2048 (P : Nat → Prop) : Prop := P 140 → ¬ P 3 → ¬ P 9 → False
def C2049 (P : Nat → Prop) : Prop := P 139 → ¬ P 2 → ¬ P 9 → False
def C2050 (P : Nat → Prop) : Prop := P 138 → P 118 → ¬ P 13 → False
def C2051 (P : Nat → Prop) : Prop := P 138 → P 78 → ¬ P 11 → False
def C2052 (P : Nat → Prop) : Prop := P 138 → P 15 → ¬ P 3 → False
def C2055 (P : Nat → Prop) : Prop := P 137 → P 28 → ¬ P 21 → False
def C2056 (P : Nat → Prop) : Prop := P 137 → P 15 → ¬ P 3 → False
def C2058 (P : Nat → Prop) : Prop := P 136 → ¬ P 3 → ¬ P 9 → False
def C2059 (P : Nat → Prop) : Prop := P 135 → ¬ P 2 → ¬ P 9 → False
def C2061 (P : Nat → Prop) : Prop := P 134 → P 94 → ¬ P 17 → False
def C2064 (P : Nat → Prop) : Prop := P 134 → P 24 → ¬ P 8 → False
def C2066 (P : Nat → Prop) : Prop := P 134 → P 13 → ¬ P 2 → False
def C2069 (P : Nat → Prop) : Prop := P 133 → P 93 → P 17 → False
def C2070 (P : Nat → Prop) : Prop := P 133 → P 24 → ¬ P 8 → False
def C2073 (P : Nat → Prop) : Prop := P 132 → P 44 → P 12 → False
def C2074 (P : Nat → Prop) : Prop := P 132 → P 24 → P 3 → False
def C2075 (P : Nat → Prop) : Prop := P 132 → ¬ P 8 → ¬ P 14 → False
def C2080 (P : Nat → Prop) : Prop := P 131 → P 14 → P 3 → False
def C2081 (P : Nat → Prop) : Prop := P 131 → ¬ P 3 → ¬ P 14 → False
def C2082 (P : Nat → Prop) : Prop := P 130 → P 94 → ¬ P 17 → False
def C2083 (P : Nat → Prop) : Prop := P 130 → P 74 → ¬ P 17 → False
def C2084 (P : Nat → Prop) : Prop := P 130 → P 24 → ¬ P 8 → False
def C2085 (P : Nat → Prop) : Prop := P 130 → P 14 → ¬ P 1 → False
def C2087 (P : Nat → Prop) : Prop := P 129 → P 93 → P 17 → False
def C2088 (P : Nat → Prop) : Prop := P 129 → P 24 → ¬ P 8 → False
def C2089 (P : Nat → Prop) : Prop := P 129 → P 14 → ¬ P 1 → False
def C2091 (P : Nat → Prop) : Prop := P 128 → P 72 → P 12 → False
def C2093 (P : Nat → Prop) : Prop := P 128 → P 48 → P 14 → False
def C2094 (P : Nat → Prop) : Prop := P 128 → P 8 → ¬ P 1 → False
def C2095 (P : Nat → Prop) : Prop := P 128 → ¬ P 8 → ¬ P 14 → False
def C2097 (P : Nat → Prop) : Prop := P 127 → P 83 → ¬ P 0 → False
def C2099 (P : Nat → Prop) : Prop := P 127 → P 14 → P 8 → False
def C2100 (P : Nat → Prop) : Prop := P 127 → ¬ P 1 → ¬ P 14 → False
def C2104 (P : Nat → Prop) : Prop := P 126 → P 24 → ¬ P 3 → False
def C2105 (P : Nat → Prop) : Prop := P 126 → P 14 → ¬ P 1 → False
def C2107 (P : Nat → Prop) : Prop := P 125 → P 24 → ¬ P 3 → False
def C2108 (P : Nat → Prop) : Prop := P 125 → P 14 → ¬ P 1 → False
def C2112 (P : Nat → Prop) : Prop := P 124 → P 3 → ¬ P 1 → False
def C2113 (P : Nat → Prop) : Prop := P 124 → ¬ P 3 → ¬ P 14 → False
def C2114 (P : Nat → Prop) : Prop := P 123 → P 103 → P 33 → False
def C2115 (P : Nat → Prop) : Prop := P 123 → P 83 → P 31 → False
def C2116 (P : Nat → Prop) : Prop := P 123 → P 14 → P 3 → False
def C2117 (P : Nat → Prop) : Prop := P 123 → ¬ P 1 → ¬ P 14 → False
def C2119 (P : Nat → Prop) : Prop := P 122 → P 82 → ¬ P 20 → False
def C2120 (P : Nat → Prop) : Prop := P 122 → P 24 → ¬ P 3 → False
def C2121 (P : Nat → Prop) : Prop := P 122 → P 3 → ¬ P 1 → False
def C2122 (P : Nat → Prop) : Prop := P 121 → P 24 → ¬ P 3 → False
def C2123 (P : Nat → Prop) : Prop := P 121 → P 3 → ¬ P 1 → False
def C2124 (P : Nat → Prop) : Prop := P 120 → P 3 → ¬ P 1 → False
def C2125 (P : Nat → Prop) : Prop := P 120 → ¬ P 3 → ¬ P 8 → False
def C2126 (P : Nat → Prop) : Prop := P 119 → P 8 → P 3 → False
def C2127 (P : Nat → Prop) : Prop := P 119 → ¬ P 1 → ¬ P 8 → False
def C2128 (P : Nat → Prop) : Prop := P 118 → P 98 → P 9 → False
def C2129 (P : Nat → Prop) : Prop := P 118 → P 98 → ¬ P 9 → False
def C2131 (P : Nat → Prop) : Prop := P 118 → P 14 → ¬ P 3 → False
def C2132 (P : Nat → Prop) : Prop := P 118 → P 3 → ¬ P 1 → False
def C2135 (P : Nat → Prop) : Prop := P 117 → P 97 → P 9 → False
def C2137 (P : Nat → Prop) : Prop := P 117 → P 27 → ¬ P 20 → False
def C2138 (P : Nat → Prop) : Prop := P 117 → P 14 → ¬ P 3 → False
def C2139 (P : Nat → Prop) : Prop := P 117 → P 3 → ¬ P 1 → False
def C2140 (P : Nat → Prop) : Prop := P 116 → P 3 → ¬ P 1 → False
def C2141 (P : Nat → Prop) : Prop := P 116 → ¬ P 3 → ¬ P 8 → False
def C2142 (P : Nat → Prop) : Prop := P 115 → P 8 → P 3 → False
def C2143 (P : Nat → Prop) : Prop := P 115 → ¬ P 1 → ¬ P 8 → False
def C2144 (P : Nat → Prop) : Prop := P 114 → P 94 → ¬ P 16 → False
def C2145 (P : Nat → Prop) : Prop := P 114 → P 74 → ¬ P 16 → False
def C2146 (P : Nat → Prop) : Prop := P 114 → P 70 → ¬ P 23 → False
def C2147 (P : Nat → Prop) : Prop := P 114 → P 23 → ¬ P 7 → False
def C2148 (P : Nat → Prop) : Prop := P 114 → P 13 → ¬ P 2 → False
def C2149 (P : Nat → Prop) : Prop := P 113 → P 93 → P 16 → False
def C2150 (P : Nat → Prop) : Prop := P 113 → P 73 → P 16 → False
def C2151 (P : Nat → Prop) : Prop := P 113 → P 69 → P 23 → False
def C2152 (P : Nat → Prop) : Prop := P 113 → P 23 → ¬ P 7 → False
def C2153 (P : Nat → Prop) : Prop := P 113 → P 13 → ¬ P 2 → False
def C2156 (P : Nat → Prop) : Prop := P 112 → ¬ P 7 → ¬ P 13 → False
def C2159 (P : Nat → Prop) : Prop := P 111 → ¬ P 2 → ¬ P 13 → False
def C2160 (P : Nat → Prop) : Prop := P 110 → P 94 → ¬ P 16 → False
def C2161 (P : Nat → Prop) : Prop := P 110 → P 74 → ¬ P 16 → False
def C2162 (P : Nat → Prop) : Prop := P 110 → P 23 → ¬ P 7 → False
def C2163 (P : Nat → Prop) : Prop := P 110 → P 13 → ¬ P 1 → False
def C2164 (P : Nat → Prop) : Prop := P 109 → P 93 → P 16 → False
def C2165 (P : Nat → Prop) : Prop := P 109 → P 73 → P 16 → False
def C2166 (P : Nat → Prop) : Prop := P 109 → P 23 → ¬ P 7 → False
def C2167 (P : Nat → Prop) : Prop := P 109 → P 13 → ¬ P 1 → False
def C2168 (P : Nat → Prop) : Prop := P 108 → P 72 → P 11 → False
def C2171 (P : Nat → Prop) : Prop := P 108 → P 48 → P 13 → False
def C2172 (P : Nat → Prop) : Prop := P 108 → ¬ P 7 → ¬ P 13 → False
def C2173 (P : Nat → Prop) : Prop := P 107 → ¬ P 1 → ¬ P 13 → False
def C2174 (P : Nat → Prop) : Prop := P 106 → P 70 → ¬ P 13 → False
def C2175 (P : Nat → Prop) : Prop := P 106 → P 23 → ¬ P 2 → False
def C2177 (P : Nat → Prop) : Prop := P 105 → P 69 → P 13 → False
def C2178 (P : Nat → Prop) : Prop := P 105 → P 23 → ¬ P 2 → False
def C2181 (P : Nat → Prop) : Prop := P 104 → P 64 → P 10 → False
def C2182 (P : Nat → Prop) : Prop := P 104 → ¬ P 2 → ¬ P 13 → False
def C2183 (P : Nat → Prop) : Prop := P 103 → ¬ P 1 → ¬ P 13 → False
def C2184 (P : Nat → Prop) : Prop := P 102 → P 70 → ¬ P 7 → False
def C2185 (P : Nat → Prop) : Prop := P 102 → P 62 → ¬ P 20 → False
def C2186 (P : Nat → Prop) : Prop := P 102 → P 23 → ¬ P 2 → False
def C2187 (P : Nat → Prop) : Prop := P 101 → P 69 → P 7 → False
def C2188 (P : Nat → Prop) : Prop := P 101 → P 61 → P 20 → False
def C2189 (P : Nat → Prop) : Prop := P 101 → P 23 → ¬ P 2 → False
def C2190 (P : Nat → Prop) : Prop := P 100 → ¬ P 2 → ¬ P 7 → False
def C2191 (P : Nat → Prop) : Prop := P 99 → ¬ P 1 → ¬ P 7 → False
def C2192 (P : Nat → Prop) : Prop := P 98 → P 58 → ¬ P 10 → False
def C2193 (P : Nat → Prop) : Prop := P 98 → P 13 → ¬ P 2 → False
def C2194 (P : Nat → Prop) : Prop := P 97 → P 58 → ¬ P 10 → False
def C2195 (P : Nat → Prop) : Prop := P 97 → P 26 → ¬ P 20 → False
def C2197 (P : Nat → Prop) : Prop := P 97 → P 13 → ¬ P 2 → False
def C2198 (P : Nat → Prop) : Prop := P 96 → ¬ P 2 → ¬ P 7 → False
def C2199 (P : Nat → Prop) : Prop := P 95 → ¬ P 1 → ¬ P 7 → False
def C2200 (P : Nat → Prop) : Prop := P 94 → P 70 → ¬ P 16 → False
def C2203 (P : Nat → Prop) : Prop := P 94 → P 22 → ¬ P 6 → False
def C2204 (P : Nat → Prop) : Prop := P 94 → P 20 → ¬ P 4 → False
def C2206 (P : Nat → Prop) : Prop := P 94 → P 11 → ¬ P 2 → False
def C2210 (P : Nat → Prop) : Prop := P 93 → P 49 → P 17 → False
def C2211 (P : Nat → Prop) : Prop := P 93 → P 22 → ¬ P 6 → False
def C2213 (P : Nat → Prop) : Prop := P 92 → P 22 → P 3 → False
def C2214 (P : Nat → Prop) : Prop := P 92 → ¬ P 6 → ¬ P 12 → False
def C2216 (P : Nat → Prop) : Prop := P 91 → P 12 → P 3 → False
def C2217 (P : Nat → Prop) : Prop := P 91 → ¬ P 3 → ¬ P 12 → False
def C2218 (P : Nat → Prop) : Prop := P 90 → P 74 → ¬ P 17 → False
def C2219 (P : Nat → Prop) : Prop := P 90 → P 70 → P 18 → False
def C2222 (P : Nat → Prop) : Prop := P 90 → P 22 → ¬ P 6 → False
def C2223 (P : Nat → Prop) : Prop := P 90 → P 12 → ¬ P 0 → False
def C2225 (P : Nat → Prop) : Prop := P 89 → P 73 → P 17 → False
def C2228 (P : Nat → Prop) : Prop := P 89 → P 22 → ¬ P 6 → False
def C2229 (P : Nat → Prop) : Prop := P 89 → P 12 → ¬ P 0 → False
def C2231 (P : Nat → Prop) : Prop := P 88 → P 72 → P 12 → False
def C2232 (P : Nat → Prop) : Prop := P 88 → P 52 → P 12 → False
def C2233 (P : Nat → Prop) : Prop := P 88 → P 48 → P 27 → False
def C2234 (P : Nat → Prop) : Prop := P 88 → P 6 → ¬ P 0 → False
def C2235 (P : Nat → Prop) : Prop := P 88 → ¬ P 6 → ¬ P 12 → False
def C2237 (P : Nat → Prop) : Prop := P 87 → P 12 → P 6 → False
def C2238 (P : Nat → Prop) : Prop := P 87 → ¬ P 0 → ¬ P 12 → False
def C2240 (P : Nat → Prop) : Prop := P 86 → P 46 → ¬ P 14 → False
def C2241 (P : Nat → Prop) : Prop := P 86 → P 22 → ¬ P 3 → False
def C2242 (P : Nat → Prop) : Prop := P 86 → P 12 → ¬ P 0 → False
def C2245 (P : Nat → Prop) : Prop := P 85 → P 22 → ¬ P 3 → False
def C2246 (P : Nat → Prop) : Prop := P 85 → P 12 → ¬ P 0 → False
def C2248 (P : Nat → Prop) : Prop := P 84 → P 64 → P 25 → False
def C2249 (P : Nat → Prop) : Prop := P 84 → P 44 → P 24 → False
def C2250 (P : Nat → Prop) : Prop := P 84 → P 3 → ¬ P 0 → False
def C2251 (P : Nat → Prop) : Prop := P 84 → ¬ P 3 → ¬ P 12 → False
def C2252 (P : Nat → Prop) : Prop := P 83 → P 12 → P 3 → False
def C2253 (P : Nat → Prop) : Prop := P 83 → ¬ P 0 → ¬ P 12 → False
def C2254 (P : Nat → Prop) : Prop := P 82 → P 62 → ¬ P 9 → False
def C2255 (P : Nat → Prop) : Prop := P 82 → P 42 → ¬ P 8 → False
def C2256 (P : Nat → Prop) : Prop := P 82 → P 22 → ¬ P 3 → False
def C2257 (P : Nat → Prop) : Prop := P 82 → P 3 → ¬ P 0 → False
def C2258 (P : Nat → Prop) : Prop := P 81 → P 61 → P 9 → False
def C2259 (P : Nat → Prop) : Prop := P 81 → P 41 → P 8 → False
def C2260 (P : Nat → Prop) : Prop := P 81 → P 22 → ¬ P 3 → False
def C2261 (P : Nat → Prop) : Prop := P 81 → P 3 → ¬ P 0 → False
def C2262 (P : Nat → Prop) : Prop := P 80 → P 3 → ¬ P 0 → False
def C2263 (P : Nat → Prop) : Prop := P 80 → ¬ P 3 → ¬ P 6 → False
def C2264 (P : Nat → Prop) : Prop := P 79 → P 6 → P 3 → False
def C2265 (P : Nat → Prop) : Prop := P 79 → ¬ P 0 → ¬ P 6 → False
def C2266 (P : Nat → Prop) : Prop := P 78 → P 58 → P 9 → False
def C2267 (P : Nat → Prop) : Prop := P 78 → P 58 → ¬ P 9 → False
def C2268 (P : Nat → Prop) : Prop := P 78 → P 38 → ¬ P 8 → False
def C2269 (P : Nat → Prop) : Prop := P 78 → P 12 → ¬ P 3 → False
def C2270 (P : Nat → Prop) : Prop := P 78 → P 3 → ¬ P 0 → False
def C2271 (P : Nat → Prop) : Prop := P 77 → P 58 → P 9 → False
def C2272 (P : Nat → Prop) : Prop := P 77 → P 58 → ¬ P 9 → False
def C2273 (P : Nat → Prop) : Prop := P 77 → P 38 → ¬ P 8 → False
def C2275 (P : Nat → Prop) : Prop := P 77 → P 24 → ¬ P 20 → False
def C2276 (P : Nat → Prop) : Prop := P 77 → P 12 → ¬ P 3 → False
def C2277 (P : Nat → Prop) : Prop := P 77 → P 3 → ¬ P 0 → False
def C2278 (P : Nat → Prop) : Prop := P 76 → P 3 → ¬ P 0 → False
def C2279 (P : Nat → Prop) : Prop := P 76 → ¬ P 3 → ¬ P 6 → False
def C2280 (P : Nat → Prop) : Prop := P 75 → P 6 → P 3 → False
def C2281 (P : Nat → Prop) : Prop := P 75 → ¬ P 0 → ¬ P 6 → False
def C2282 (P : Nat → Prop) : Prop := P 74 → P 50 → ¬ P 16 → False
def C2283 (P : Nat → Prop) : Prop := P 74 → P 21 → ¬ P 5 → False
def C2285 (P : Nat → Prop) : Prop := P 74 → P 11 → ¬ P 2 → False
def C2288 (P : Nat → Prop) : Prop := P 73 → P 49 → P 16 → False
def C2289 (P : Nat → Prop) : Prop := P 73 → P 21 → ¬ P 5 → False
def C2290 (P : Nat → Prop) : Prop := P 73 → P 11 → ¬ P 2 → False
def C2291 (P : Nat → Prop) : Prop := P 72 → P 21 → P 2 → False
def C2292 (P : Nat → Prop) : Prop := P 72 → ¬ P 5 → ¬ P 11 → False
def C2293 (P : Nat → Prop) : Prop := P 71 → P 11 → P 2 → False
def C2294 (P : Nat → Prop) : Prop := P 71 → ¬ P 2 → ¬ P 11 → False
def C2295 (P : Nat → Prop) : Prop := P 70 → P 54 → ¬ P 16 → False
def C2296 (P : Nat → Prop) : Prop := P 70 → P 50 → ¬ P 16 → False
def C2297 (P : Nat → Prop) : Prop := P 70 → P 21 → ¬ P 5 → False
def C2298 (P : Nat → Prop) : Prop := P 70 → P 11 → ¬ P 0 → False
def C2299 (P : Nat → Prop) : Prop := P 70 → P 5 → ¬ P 0 → False
def C2302 (P : Nat → Prop) : Prop := P 69 → P 21 → ¬ P 5 → False
def C2303 (P : Nat → Prop) : Prop := P 69 → P 11 → ¬ P 0 → False
def C2304 (P : Nat → Prop) : Prop := P 69 → P 5 → ¬ P 0 → False
def C2305 (P : Nat → Prop) : Prop := P 68 → P 52 → P 11 → False
def C2306 (P : Nat → Prop) : Prop := P 68 → P 48 → P 26 → False
def C2307 (P : Nat → Prop) : Prop := P 68 → P 5 → ¬ P 0 → False
def C2308 (P : Nat → Prop) : Prop := P 68 → ¬ P 5 → ¬ P 11 → False
def C2309 (P : Nat → Prop) : Prop := P 67 → P 11 → P 5 → False
def C2310 (P : Nat → Prop) : Prop := P 67 → ¬ P 0 → ¬ P 11 → False
def C2311 (P : Nat → Prop) : Prop := P 66 → P 46 → ¬ P 13 → False
def C2312 (P : Nat → Prop) : Prop := P 66 → P 21 → ¬ P 2 → False
def C2313 (P : Nat → Prop) : Prop := P 66 → P 11 → ¬ P 0 → False
def C2315 (P : Nat → Prop) : Prop := P 65 → P 45 → P 13 → False
def C2316 (P : Nat → Prop) : Prop := P 65 → P 21 → ¬ P 2 → False
def C2317 (P : Nat → Prop) : Prop := P 65 → P 11 → ¬ P 0 → False
def C2319 (P : Nat → Prop) : Prop := P 64 → P 44 → P 23 → False
def C2320 (P : Nat → Prop) : Prop := P 64 → P 2 → ¬ P 0 → False
def C2321 (P : Nat → Prop) : Prop := P 64 → ¬ P 2 → ¬ P 11 → False
def C2322 (P : Nat → Prop) : Prop := P 63 → P 11 → P 2 → False
def C2323 (P : Nat → Prop) : Prop := P 63 → ¬ P 0 → ¬ P 11 → False
def C2324 (P : Nat → Prop) : Prop := P 62 → P 42 → ¬ P 7 → False
def C2325 (P : Nat → Prop) : Prop := P 62 → P 21 → ¬ P 2 → False
def C2326 (P : Nat → Prop) : Prop := P 62 → P 2 → ¬ P 0 → False
def C2327 (P : Nat → Prop) : Prop := P 61 → P 41 → P 7 → False
def C2328 (P : Nat → Prop) : Prop := P 61 → P 21 → ¬ P 2 → False
def C2329 (P : Nat → Prop) : Prop := P 61 → P 2 → ¬ P 0 → False
def C2330 (P : Nat → Prop) : Prop := P 60 → P 2 → ¬ P 0 → False
def C2331 (P : Nat → Prop) : Prop := P 60 → ¬ P 2 → ¬ P 5 → False
def C2332 (P : Nat → Prop) : Prop := P 59 → P 5 → P 2 → False
def C2333 (P : Nat → Prop) : Prop := P 59 → ¬ P 0 → ¬ P 5 → False
def C2337 (P : Nat → Prop) : Prop := P 58 → P 11 → ¬ P 2 → False
def C2338 (P : Nat → Prop) : Prop := P 58 → P 2 → ¬ P 0 → False
def C2340 (P : Nat → Prop) : Prop := P 57 → P 38 → ¬ P 7 → False
def C2342 (P : Nat → Prop) : Prop := P 57 → P 37 → ¬ P 7 → False
def C2343 (P : Nat → Prop) : Prop := P 57 → P 23 → ¬ P 20 → False
def C2344 (P : Nat → Prop) : Prop := P 57 → P 11 → ¬ P 2 → False
def C2345 (P : Nat → Prop) : Prop := P 57 → P 2 → ¬ P 0 → False
def C2346 (P : Nat → Prop) : Prop := P 56 → P 2 → ¬ P 0 → False
def C2347 (P : Nat → Prop) : Prop := P 56 → ¬ P 2 → ¬ P 5 → False
def C2348 (P : Nat → Prop) : Prop := P 55 → P 5 → P 2 → False
def C2349 (P : Nat → Prop) : Prop := P 55 → ¬ P 0 → ¬ P 5 → False
def C2350 (P : Nat → Prop) : Prop := P 54 → P 20 → ¬ P 4 → False
def C2351 (P : Nat → Prop) : Prop := P 54 → P 10 → ¬ P 1 → False
def C2352 (P : Nat → Prop) : Prop := P 53 → P 20 → ¬ P 4 → False
def C2353 (P : Nat → Prop) : Prop := P 53 → P 10 → ¬ P 1 → False
def C2354 (P : Nat → Prop) : Prop := P 52 → P 20 → P 1 → False
def C2355 (P : Nat → Prop) : Prop := P 52 → ¬ P 4 → ¬ P 10 → False
def C2356 (P : Nat → Prop) : Prop := P 51 → P 10 → P 1 → False
def C2357 (P : Nat → Prop) : Prop := P 51 → ¬ P 1 → ¬ P 10 → False
def C2358 (P : Nat → Prop) : Prop := P 50 → P 20 → ¬ P 4 → False
def C2359 (P : Nat → Prop) : Prop := P 50 → P 10 → ¬ P 0 → False
def C2361 (P : Nat → Prop) : Prop := P 49 → P 20 → ¬ P 4 → False
def C2362 (P : Nat → Prop) : Prop := P 49 → P 10 → ¬ P 0 → False
def C2365 (P : Nat → Prop) : Prop := P 48 → ¬ P 4 → ¬ P 10 → False
def C2366 (P : Nat → Prop) : Prop := P 47 → P 10 → P 4 → False
def C2367 (P : Nat → Prop) : Prop := P 47 → ¬ P 0 → ¬ P 10 → False
def C2368 (P : Nat → Prop) : Prop := P 46 → P 20 → ¬ P 1 → False
def C2371 (P : Nat → Prop) : Prop := P 45 → P 20 → ¬ P 1 → False
def C2375 (P : Nat → Prop) : Prop := P 44 → ¬ P 1 → ¬ P 10 → False
def C2376 (P : Nat → Prop) : Prop := P 43 → P 10 → P 1 → False
def C2377 (P : Nat → Prop) : Prop := P 43 → ¬ P 0 → ¬ P 10 → False
def C2378 (P : Nat → Prop) : Prop := P 42 → P 20 → ¬ P 1 → False
def C2380 (P : Nat → Prop) : Prop := P 41 → P 20 → ¬ P 1 → False
def C2383 (P : Nat → Prop) : Prop := P 40 → ¬ P 1 → ¬ P 4 → False
def C2384 (P : Nat → Prop) : Prop := P 39 → P 4 → P 1 → False
def C2385 (P : Nat → Prop) : Prop := P 39 → ¬ P 0 → ¬ P 4 → False
def C2386 (P : Nat → Prop) : Prop := P 38 → P 10 → ¬ P 1 → False
def C2388 (P : Nat → Prop) : Prop := P 37 → P 10 → ¬ P 1 → False
def C2391 (P : Nat → Prop) : Prop := P 36 → ¬ P 1 → ¬ P 4 → False
def C2392 (P : Nat → Prop) : Prop := P 35 → P 4 → P 1 → False
def C2393 (P : Nat → Prop) : Prop := P 35 → ¬ P 0 → ¬ P 4 → False
def C2407 (P : Nat → Prop) : Prop := P 433 → P 409 → P 34 → P 30 → False
def C2409 (P : Nat → Prop) : Prop := P 433 → P 261 → P 15 → ¬ P 2 → False
def C2410 (P : Nat → Prop) : Prop := P 433 → P 257 → P 34 → P 25 → False
def C2412 (P : Nat → Prop) : Prop := P 433 → P 245 → P 11 → ¬ P 2 → False
def C2415 (P : Nat → Prop) : Prop := P 429 → P 269 → P 8 → ¬ P 3 → False
def C2416 (P : Nat → Prop) : Prop := P 429 → P 265 → P 6 → ¬ P 3 → False
def C2417 (P : Nat → Prop) : Prop := P 425 → P 409 → P 30 → P 29 → False
def C2418 (P : Nat → Prop) : Prop := P 425 → P 353 → P 317 → P 30 → False
def C2425 (P : Nat → Prop) : Prop := P 421 → P 84 → P 13 → P 10 → False
def C2430 (P : Nat → Prop) : Prop := P 413 → P 265 → P 18 → ¬ P 5 → False
def C2435 (P : Nat → Prop) : Prop := P 413 → P 9 → ¬ P 3 → ¬ P 14 → False
def C2436 (P : Nat → Prop) : Prop := P 409 → P 313 → P 33 → P 9 → False
def C2440 (P : Nat → Prop) : Prop := P 405 → P 325 → P 30 → P 8 → False
def C2447 (P : Nat → Prop) : Prop := P 401 → P 84 → P 13 → P 10 → False
def C2449 (P : Nat → Prop) : Prop := P 397 → P 225 → P 8 → ¬ P 3 → False
def C2450 (P : Nat → Prop) : Prop := P 397 → P 184 → P 64 → P 22 → False
def C2451 (P : Nat → Prop) : Prop := P 397 → P 84 → P 48 → P 11 → False
def C2452 (P : Nat → Prop) : Prop := P 394 → P 9 → ¬ P 3 → ¬ P 12 → False
def C2453 (P : Nat → Prop) : Prop := P 393 → P 317 → P 309 → P 9 → False
def C2454 (P : Nat → Prop) : Prop := P 393 → P 313 → P 31 → P 9 → False
def C2456 (P : Nat → Prop) : Prop := P 393 → P 9 → ¬ P 3 → ¬ P 12 → False
def C2459 (P : Nat → Prop) : Prop := P 386 → P 38 → P 29 → ¬ P 27 → False
def C2461 (P : Nat → Prop) : Prop := P 381 → P 357 → P 30 → P 20 → False
def C2470 (P : Nat → Prop) : Prop := P 369 → P 345 → P 29 → P 26 → False
def C2471 (P : Nat → Prop) : Prop := P 369 → P 329 → P 233 → P 30 → False
def C2473 (P : Nat → Prop) : Prop := P 369 → P 305 → P 30 → P 8 → False
def C2474 (P : Nat → Prop) : Prop := P 369 → P 245 → P 192 → P 18 → False
def C2475 (P : Nat → Prop) : Prop := P 369 → P 241 → P 48 → P 15 → False
def C2476 (P : Nat → Prop) : Prop := P 369 → P 111 → P 30 → P 9 → False
def C2478 (P : Nat → Prop) : Prop := P 365 → P 329 → P 30 → P 9 → False
def C2481 (P : Nat → Prop) : Prop := P 365 → P 241 → P 92 → P 15 → False
def C2483 (P : Nat → Prop) : Prop := P 365 → P 9 → ¬ P 2 → ¬ P 13 → False
def C2484 (P : Nat → Prop) : Prop := P 361 → P 325 → P 9 → ¬ P 8 → False
def C2485 (P : Nat → Prop) : Prop := P 361 → P 277 → P 241 → P 92 → False
def C2486 (P : Nat → Prop) : Prop := P 361 → P 9 → ¬ P 5 → ¬ P 16 → False
def C2487 (P : Nat → Prop) : Prop := P 357 → P 325 → P 33 → P 14 → False
def C2488 (P : Nat → Prop) : Prop := P 357 → P 321 → P 32 → P 12 → False
def C2491 (P : Nat → Prop) : Prop := P 357 → P 15 → ¬ P 11 → ¬ P 16 → False
def C2499 (P : Nat → Prop) : Prop := P 353 → P 67 → ¬ P 4 → ¬ P 7 → False
def C2500 (P : Nat → Prop) : Prop := P 353 → P 63 → ¬ P 1 → ¬ P 7 → False
def C2506 (P : Nat → Prop) : Prop := P 349 → P 313 → P 31 → P 9 → False
def C2507 (P : Nat → Prop) : Prop := P 349 → P 273 → P 9 → ¬ P 8 → False
def C2508 (P : Nat → Prop) : Prop := P 349 → P 269 → P 19 → ¬ P 7 → False
def C2515 (P : Nat → Prop) : Prop := P 349 → P 47 → ¬ P 4 → ¬ P 7 → False
def C2516 (P : Nat → Prop) : Prop := P 349 → P 43 → ¬ P 1 → ¬ P 7 → False
def C2524 (P : Nat → Prop) : Prop := P 345 → P 237 → P 92 → P 10 → False
def C2525 (P : Nat → Prop) : Prop := P 345 → P 237 → P 72 → P 10 → False
def C2527 (P : Nat → Prop) : Prop := P 345 → P 88 → P 28 → P 10 → False
def C2529 (P : Nat → Prop) : Prop := P 341 → P 245 → P 11 → ¬ P 2 → False
def C2533 (P : Nat → Prop) : Prop := P 337 → P 104 → P 48 → P 10 → False
def C2536 (P : Nat → Prop) : Prop := P 334 → P 27 → ¬ P 6 → ¬ P 9 → False
def C2538 (P : Nat → Prop) : Prop := P 333 → P 265 → P 18 → P 11 → False
def C2539 (P : Nat → Prop) : Prop := P 333 → P 257 → P 34 → P 15 → False
def C2543 (P : Nat → Prop) : Prop := P 329 → P 111 → P 30 → ¬ P 9 → False
def C2544 (P : Nat → Prop) : Prop := P 329 → P 103 → ¬ P 5 → ¬ P 9 → False
def C2545 (P : Nat → Prop) : Prop := P 325 → P 309 → P 30 → P 19 → False
def C2546 (P : Nat → Prop) : Prop := P 325 → P 265 → P 30 → P 12 → False
def C2547 (P : Nat → Prop) : Prop := P 325 → P 257 → P 33 → P 14 → False
def C2548 (P : Nat → Prop) : Prop := P 325 → P 229 → P 26 → P 19 → False
def C2549 (P : Nat → Prop) : Prop := P 325 → P 177 → P 29 → P 8 → False
def C2550 (P : Nat → Prop) : Prop := P 325 → P 107 → P 30 → ¬ P 8 → False
def C2551 (P : Nat → Prop) : Prop := P 323 → P 258 → P 19 → P 15 → False
def C2552 (P : Nat → Prop) : Prop := P 321 → P 257 → P 32 → P 12 → False
def C2553 (P : Nat → Prop) : Prop := P 321 → P 197 → P 27 → P 6 → False
def C2554 (P : Nat → Prop) : Prop := P 321 → P 177 → P 28 → P 6 → False
def C2556 (P : Nat → Prop) : Prop := P 321 → P 107 → ¬ P 3 → ¬ P 8 → False
def C2557 (P : Nat → Prop) : Prop := P 319 → P 258 → P 18 → P 15 → False
def C2569 (P : Nat → Prop) : Prop := P 314 → P 24 → ¬ P 3 → ¬ P 9 → False
def C2570 (P : Nat → Prop) : Prop := P 313 → P 289 → P 33 → P 30 → False
def C2571 (P : Nat → Prop) : Prop := P 313 → P 229 → P 33 → P 23 → False
def C2572 (P : Nat → Prop) : Prop := P 313 → P 91 → P 31 → ¬ P 9 → False
def C2579 (P : Nat → Prop) : Prop := P 303 → P 118 → P 19 → P 9 → False
def C2580 (P : Nat → Prop) : Prop := P 301 → P 277 → P 30 → P 11 → False
def C2581 (P : Nat → Prop) : Prop := P 301 → P 269 → P 30 → P 14 → False
def C2585 (P : Nat → Prop) : Prop := P 299 → P 118 → P 15 → P 9 → False
def C2586 (P : Nat → Prop) : Prop := P 298 → P 146 → P 94 → ¬ P 16 → False
def C2587 (P : Nat → Prop) : Prop := P 297 → P 285 → P 273 → P 12 → False
def C2594 (P : Nat → Prop) : Prop := P 297 → P 145 → P 93 → P 16 → False
def C2595 (P : Nat → Prop) : Prop := P 296 → P 190 → P 166 → ¬ P 11 → False
def C2596 (P : Nat → Prop) : Prop := P 294 → P 46 → P 19 → ¬ P 22 → False
def C2597 (P : Nat → Prop) : Prop := P 294 → P 38 → P 19 → ¬ P 8 → False
def C2598 (P : Nat → Prop) : Prop := P 290 → P 46 → P 19 → ¬ P 21 → False
def C2599 (P : Nat → Prop) : Prop := P 290 → P 38 → P 19 → ¬ P 7 → False
def C2602 (P : Nat → Prop) : Prop := P 274 → P 58 → ¬ P 0 → ¬ P 7 → False
def C2603 (P : Nat → Prop) : Prop := P 274 → P 22 → ¬ P 3 → ¬ P 8 → False
def C2604 (P : Nat → Prop) : Prop := P 273 → P 87 → ¬ P 4 → ¬ P 8 → False
def C2605 (P : Nat → Prop) : Prop := P 273 → P 83 → ¬ P 1 → ¬ P 8 → False
def C2606 (P : Nat → Prop) : Prop := P 273 → P 67 → ¬ P 4 → ¬ P 7 → False
def C2607 (P : Nat → Prop) : Prop := P 273 → P 63 → ¬ P 1 → ¬ P 7 → False
def C2608 (P : Nat → Prop) : Prop := P 270 → P 58 → P 19 → ¬ P 7 → False
def C2609 (P : Nat → Prop) : Prop := P 269 → P 245 → P 19 → P 16 → False
def C2610 (P : Nat → Prop) : Prop := P 269 → P 241 → P 19 → P 13 → False
def C2611 (P : Nat → Prop) : Prop := P 266 → P 78 → ¬ P 8 → ¬ P 17 → False
def C2612 (P : Nat → Prop) : Prop := P 266 → P 62 → P 18 → ¬ P 16 → False
def C2615 (P : Nat → Prop) : Prop := P 262 → P 78 → ¬ P 8 → ¬ P 14 → False
def C2616 (P : Nat → Prop) : Prop := P 262 → P 62 → P 19 → ¬ P 14 → False
def C2621 (P : Nat → Prop) : Prop := P 258 → P 106 → P 74 → P 15 → False
def C2635 (P : Nat → Prop) : Prop := P 254 → P 58 → ¬ P 7 → ¬ P 30 → False
def C2639 (P : Nat → Prop) : Prop := P 253 → P 189 → P 21 → P 19 → False
def C2643 (P : Nat → Prop) : Prop := P 253 → P 57 → P 30 → P 7 → False
def C2644 (P : Nat → Prop) : Prop := P 250 → P 78 → ¬ P 0 → ¬ P 9 → False
def C2648 (P : Nat → Prop) : Prop := P 249 → P 189 → P 20 → P 19 → False
def C2649 (P : Nat → Prop) : Prop := P 249 → P 77 → P 29 → P 7 → False
def C2650 (P : Nat → Prop) : Prop := P 246 → P 82 → ¬ P 9 → ¬ P 20 → False
def C2652 (P : Nat → Prop) : Prop := P 246 → P 66 → ¬ P 16 → ¬ P 20 → False
def C2653 (P : Nat → Prop) : Prop := P 246 → P 58 → ¬ P 7 → ¬ P 16 → False
def C2656 (P : Nat → Prop) : Prop := P 245 → P 185 → P 20 → P 18 → False
def C2658 (P : Nat → Prop) : Prop := P 245 → P 81 → P 19 → P 16 → False
def C2659 (P : Nat → Prop) : Prop := P 245 → P 65 → P 20 → P 16 → False
def C2660 (P : Nat → Prop) : Prop := P 245 → P 57 → P 26 → P 5 → False
def C2662 (P : Nat → Prop) : Prop := P 245 → P 43 → ¬ P 0 → ¬ P 5 → False
def C2664 (P : Nat → Prop) : Prop := P 242 → P 82 → ¬ P 9 → ¬ P 20 → False
def C2666 (P : Nat → Prop) : Prop := P 242 → P 58 → ¬ P 7 → ¬ P 13 → False
def C2667 (P : Nat → Prop) : Prop := P 242 → P 31 → ¬ P 12 → ¬ P 15 → False
def C2669 (P : Nat → Prop) : Prop := P 241 → P 81 → P 19 → P 13 → False
def C2670 (P : Nat → Prop) : Prop := P 241 → P 57 → P 23 → P 2 → False
def C2671 (P : Nat → Prop) : Prop := P 241 → P 47 → ¬ P 2 → ¬ P 5 → False
def C2674 (P : Nat → Prop) : Prop := P 238 → P 138 → P 122 → P 94 → False
def C2675 (P : Nat → Prop) : Prop := P 238 → P 126 → P 94 → ¬ P 15 → False
def C2677 (P : Nat → Prop) : Prop := P 238 → P 62 → P 50 → ¬ P 2 → False
def C2683 (P : Nat → Prop) : Prop := P 237 → P 188 → P 48 → P 15 → False
def C2685 (P : Nat → Prop) : Prop := P 237 → P 184 → P 72 → P 15 → False
def C2691 (P : Nat → Prop) : Prop := P 237 → P 137 → P 121 → P 93 → False
def C2692 (P : Nat → Prop) : Prop := P 237 → P 125 → P 93 → P 15 → False
def C2694 (P : Nat → Prop) : Prop := P 237 → P 25 → ¬ P 22 → ¬ P 27 → False
def C2699 (P : Nat → Prop) : Prop := P 217 → P 185 → P 169 → P 6 → False
def C2704 (P : Nat → Prop) : Prop := P 206 → P 46 → P 19 → ¬ P 17 → False
def C2707 (P : Nat → Prop) : Prop := P 202 → P 46 → P 19 → ¬ P 8 → False
def C2708 (P : Nat → Prop) : Prop := P 191 → P 87 → P 31 → ¬ P 6 → False
def C2709 (P : Nat → Prop) : Prop := P 189 → P 165 → P 19 → P 16 → False
def C2710 (P : Nat → Prop) : Prop := P 189 → P 161 → P 19 → P 7 → False
def C2714 (P : Nat → Prop) : Prop := P 187 → P 103 → P 34 → ¬ P 4 → False
def C2715 (P : Nat → Prop) : Prop := P 186 → P 66 → P 18 → ¬ P 16 → False
def C2716 (P : Nat → Prop) : Prop := P 185 → P 161 → P 18 → P 5 → False
def C2719 (P : Nat → Prop) : Prop := P 182 → P 66 → P 19 → ¬ P 8 → False
def C2723 (P : Nat → Prop) : Prop := P 174 → P 70 → ¬ P 21 → ¬ P 23 → False
def C2726 (P : Nat → Prop) : Prop := P 173 → P 69 → P 26 → P 20 → False
def C2735 (P : Nat → Prop) : Prop := P 165 → P 85 → P 19 → P 16 → False
def C2736 (P : Nat → Prop) : Prop := P 162 → P 98 → ¬ P 4 → ¬ P 10 → False
def C2739 (P : Nat → Prop) : Prop := P 162 → P 27 → ¬ P 6 → ¬ P 9 → False
def C2740 (P : Nat → Prop) : Prop := P 161 → P 85 → P 19 → P 7 → False
def C2741 (P : Nat → Prop) : Prop := P 161 → P 69 → P 20 → P 5 → False
def C2744 (P : Nat → Prop) : Prop := P 158 → P 66 → P 50 → ¬ P 2 → False
def C2745 (P : Nat → Prop) : Prop := P 158 → P 17 → ¬ P 6 → ¬ P 9 → False
def C2746 (P : Nat → Prop) : Prop := P 157 → P 65 → P 49 → P 2 → False
def C2747 (P : Nat → Prop) : Prop := P 157 → P 17 → ¬ P 6 → ¬ P 9 → False
def C2749 (P : Nat → Prop) : Prop := P 147 → P 103 → P 33 → ¬ P 2 → False
def C2750 (P : Nat → Prop) : Prop := P 146 → P 74 → P 18 → ¬ P 12 → False
def C2753 (P : Nat → Prop) : Prop := P 142 → P 74 → P 18 → ¬ P 6 → False
def C2760 (P : Nat → Prop) : Prop := P 131 → P 83 → P 31 → ¬ P 3 → False
def C2761 (P : Nat → Prop) : Prop := P 127 → P 103 → P 33 → ¬ P 1 → False
def C2771 (P : Nat → Prop) : Prop := P 104 → P 84 → P 25 → P 10 → False
def C2772 (P : Nat → Prop) : Prop := P 102 → P 82 → ¬ P 9 → ¬ P 20 → False
def C2773 (P : Nat → Prop) : Prop := P 102 → P 58 → ¬ P 1 → ¬ P 10 → False
def C2774 (P : Nat → Prop) : Prop := P 102 → P 24 → ¬ P 3 → ¬ P 9 → False
def C2775 (P : Nat → Prop) : Prop := P 101 → P 81 → P 20 → P 9 → False
def C2776 (P : Nat → Prop) : Prop := P 98 → P 82 → P 46 → P 9 → False
def C2777 (P : Nat → Prop) : Prop := P 98 → P 82 → P 46 → ¬ P 9 → False
def C2778 (P : Nat → Prop) : Prop := P 98 → P 78 → ¬ P 9 → ¬ P 10 → False
def C2779 (P : Nat → Prop) : Prop := P 98 → P 14 → ¬ P 3 → ¬ P 9 → False
def C2780 (P : Nat → Prop) : Prop := P 97 → P 81 → P 45 → P 9 → False
def C2781 (P : Nat → Prop) : Prop := P 97 → P 77 → P 10 → P 9 → False
def C2782 (P : Nat → Prop) : Prop := P 97 → P 14 → ¬ P 3 → ¬ P 9 → False
def C2784 (P : Nat → Prop) : Prop := P 90 → P 62 → ¬ P 6 → ¬ P 9 → False
def C2785 (P : Nat → Prop) : Prop := P 90 → P 46 → ¬ P 12 → ¬ P 14 → False
def C2786 (P : Nat → Prop) : Prop := P 89 → P 61 → P 18 → P 5 → False
def C2788 (P : Nat → Prop) : Prop := P 86 → P 70 → P 18 → ¬ P 12 → False
def C2790 (P : Nat → Prop) : Prop := P 86 → P 62 → ¬ P 3 → ¬ P 9 → False
def C2791 (P : Nat → Prop) : Prop := P 86 → P 42 → ¬ P 3 → ¬ P 8 → False
def C2792 (P : Nat → Prop) : Prop := P 85 → P 61 → P 15 → P 2 → False
def C2794 (P : Nat → Prop) : Prop := P 82 → P 70 → P 18 → ¬ P 6 → False
def C2797 (P : Nat → Prop) : Prop := P 78 → P 62 → ¬ P 0 → ¬ P 9 → False
def C2798 (P : Nat → Prop) : Prop := P 78 → P 42 → ¬ P 0 → ¬ P 8 → False
def C2799 (P : Nat → Prop) : Prop := P 77 → P 61 → P 9 → P 0 → False
def C2800 (P : Nat → Prop) : Prop := P 77 → P 41 → P 8 → P 0 → False
def C2803 (P : Nat → Prop) : Prop := P 70 → P 46 → ¬ P 11 → ¬ P 13 → False
def C2804 (P : Nat → Prop) : Prop := P 70 → P 42 → ¬ P 5 → ¬ P 7 → False
def C2808 (P : Nat → Prop) : Prop := P 68 → P 44 → P 26 → P 20 → False
def C2809 (P : Nat → Prop) : Prop := P 66 → P 42 → ¬ P 2 → ¬ P 7 → False
def C2811 (P : Nat → Prop) : Prop := P 65 → P 41 → P 13 → P 1 → False
def C2812 (P : Nat → Prop) : Prop := P 62 → P 22 → ¬ P 3 → ¬ P 9 → False
def C2816 (P : Nat → Prop) : Prop := P 57 → P 9 → ¬ P 3 → ¬ P 12 → False
def C2821 (P : Nat → Prop) : Prop := P 46 → P 22 → ¬ P 3 → ¬ P 14 → False
def C2822 (P : Nat → Prop) : Prop := P 46 → P 21 → ¬ P 2 → ¬ P 13 → False
def C2823 (P : Nat → Prop) : Prop := P 42 → P 22 → ¬ P 3 → ¬ P 8 → False
def C2824 (P : Nat → Prop) : Prop := P 42 → P 21 → ¬ P 2 → ¬ P 7 → False
def C2831 (P : Nat → Prop) : Prop := P 433 → P 165 → P 20 → P 5 → ¬ P 2 → False
def C2834 (P : Nat → Prop) : Prop := P 401 → P 225 → P 23 → P 8 → ¬ P 3 → False
def C2838 (P : Nat → Prop) : Prop := P 353 → P 47 → P 30 → ¬ P 4 → ¬ P 7 → False
def C2839 (P : Nat → Prop) : Prop := P 353 → P 43 → P 30 → ¬ P 1 → ¬ P 7 → False
def C2845 (P : Nat → Prop) : Prop := P 345 → P 269 → P 19 → P 16 → ¬ P 5 → False
def C2847 (P : Nat → Prop) : Prop := P 329 → P 107 → P 30 → ¬ P 7 → ¬ P 9 → False
def C2853 (P : Nat → Prop) : Prop := P 286 → P 46 → P 19 → ¬ P 17 → ¬ P 21 → False
def C2854 (P : Nat → Prop) : Prop := P 286 → P 38 → P 19 → ¬ P 7 → ¬ P 17 → False
def C2855 (P : Nat → Prop) : Prop := P 282 → P 38 → P 19 → ¬ P 7 → ¬ P 14 → False
def C2857 (P : Nat → Prop) : Prop := P 266 → P 58 → P 19 → ¬ P 7 → ¬ P 17 → False
def C2859 (P : Nat → Prop) : Prop := P 262 → P 58 → P 19 → ¬ P 7 → ¬ P 14 → False
def C2863 (P : Nat → Prop) : Prop := P 249 → P 217 → P 185 → P 20 → P 6 → False
def C2864 (P : Nat → Prop) : Prop := P 245 → P 189 → P 20 → P 19 → P 16 → False
def C2868 (P : Nat → Prop) : Prop := P 217 → P 185 → P 173 → P 26 → P 6 → False
def C2870 (P : Nat → Prop) : Prop := P 178 → P 86 → P 74 → ¬ P 3 → ¬ P 20 → False
def C2874 (P : Nat → Prop) : Prop := P 158 → P 66 → P 54 → ¬ P 2 → ¬ P 20 → False
def C2875 (P : Nat → Prop) : Prop := P 157 → P 65 → P 53 → P 20 → P 2 → False
def C2876 (P : Nat → Prop) : Prop := P 102 → P 78 → ¬ P 1 → ¬ P 9 → ¬ P 10 → False
def C2877 (P : Nat → Prop) : Prop := P 101 → P 77 → P 20 → P 9 → P 0 → False
def C2880 (P : Nat → Prop) : Prop := P 253 → P 217 → P 185 → P 30 → P 20 → P 6 → False
def C2883 (P : Nat → Prop) : Prop := P 157 → P 85 → P 73 → P 20 → P 15 → P 2 → False
def C2887 (P : Nat → Prop) : Prop := ¬ P 29 → P 34 → ¬ P 417 → ¬ P 28 → ¬ P 27 → False
def C2888 (P : Nat → Prop) : Prop := P 74 → ¬ P 86 → ¬ P 82 → ¬ P 78 → ¬ P 27 → False
def C2889 (P : Nat → Prop) : Prop := P 70 → P 246 → ¬ P 27 → False
def C2890 (P : Nat → Prop) : Prop := P 246 → ¬ P 66 → ¬ P 62 → ¬ P 58 → ¬ P 27 → False
def C2891 (P : Nat → Prop) : Prop := P 74 → ¬ P 82 → ¬ P 46 → ¬ P 78 → ¬ P 38 → ¬ P 27 → False
def C2892 (P : Nat → Prop) : Prop := P 70 → ¬ P 46 → ¬ P 38 → ¬ P 27 → False
def C2894 (P : Nat → Prop) : Prop := P 66 → ¬ P 46 → ¬ P 38 → ¬ P 27 → False
def C2895 (P : Nat → Prop) : Prop := P 62 → ¬ P 238 → ¬ P 31 → False
def C2896 (P : Nat → Prop) : Prop := ¬ P 46 → ¬ P 62 → ¬ P 58 → ¬ P 78 → ¬ P 38 → ¬ P 27 → False
def C2897 (P : Nat → Prop) : Prop := P 46 → ¬ P 278 → P 19 → ¬ P 196 → ¬ P 200 → ¬ P 195 → ¬ P 199 → ¬ P 213 → ¬ P 209 → ¬ P 205 → ¬ P 201 → ¬ P 197 → ¬ P 208 → ¬ P 212 → ¬ P 293 → ¬ P 289 → ¬ P 285 → ¬ P 281 → ¬ P 277 → ¬ P 288 → ¬ P 292 → ¬ P 284 → ¬ P 291 → ¬ P 283 → ¬ P 287 → ¬ P 204 → ¬ P 211 → ¬ P 203 → ¬ P 207 → ¬ P 276 → ¬ P 280 → ¬ P 275 → ¬ P 279 → ¬ P 22 → ¬ P 17 → False
def C2898 (P : Nat → Prop) : Prop := P 62 → ¬ P 46 → ¬ P 78 → ¬ P 38 → ¬ P 9 → ¬ P 31 → False
def C2899 (P : Nat → Prop) : Prop := P 58 → P 19 → ¬ P 273 → ¬ P 269 → ¬ P 265 → ¬ P 261 → ¬ P 257 → ¬ P 15 → ¬ P 17 → ¬ P 30 → False
def C2900 (P : Nat → Prop) : Prop := P 46 → P 19 → ¬ P 196 → ¬ P 200 → ¬ P 195 → ¬ P 199 → ¬ P 213 → ¬ P 209 → ¬ P 205 → ¬ P 201 → ¬ P 197 → ¬ P 208 → ¬ P 212 → ¬ P 293 → ¬ P 289 → ¬ P 285 → ¬ P 281 → ¬ P 277 → ¬ P 288 → ¬ P 292 → ¬ P 284 → ¬ P 291 → ¬ P 283 → ¬ P 287 → ¬ P 204 → ¬ P 211 → ¬ P 203 → ¬ P 207 → ¬ P 276 → ¬ P 280 → ¬ P 275 → ¬ P 279 → ¬ P 22 → ¬ P 17 → False
def C2901 (P : Nat → Prop) : Prop := ¬ P 78 → ¬ P 38 → ¬ P 46 → ¬ P 58 → ¬ P 9 → ¬ P 31 → False
def C2902 (P : Nat → Prop) : Prop := ¬ P 38 → ¬ P 46 → ¬ P 58 → ¬ P 9 → ¬ P 31 → False
def C2903 (P : Nat → Prop) : Prop := P 19 → P 29 → ¬ P 213 → ¬ P 209 → ¬ P 205 → ¬ P 201 → ¬ P 197 → ¬ P 208 → ¬ P 212 → ¬ P 293 → ¬ P 289 → ¬ P 285 → ¬ P 281 → ¬ P 277 → ¬ P 288 → ¬ P 292 → ¬ P 284 → ¬ P 291 → ¬ P 283 → ¬ P 287 → ¬ P 204 → ¬ P 211 → ¬ P 203 → ¬ P 207 → ¬ P 388 → ¬ P 392 → ¬ P 384 → ¬ P 383 → ¬ P 387 → ¬ P 376 → ¬ P 380 → ¬ P 375 → ¬ P 379 → ¬ P 393 → ¬ P 391 → ¬ P 389 → ¬ P 385 → ¬ P 381 → ¬ P 377 → ¬ P 15 → ¬ P 31 → False
def C2904 (P : Nat → Prop) : Prop := P 34 → ¬ P 417 → ¬ P 293 → ¬ P 289 → ¬ P 285 → ¬ P 281 → ¬ P 277 → ¬ P 388 → ¬ P 392 → ¬ P 376 → ¬ P 380 → ¬ P 375 → ¬ P 379 → ¬ P 393 → ¬ P 391 → ¬ P 389 → ¬ P 385 → ¬ P 381 → ¬ P 377 → ¬ P 15 → ¬ P 28 → ¬ P 31 → False
def C2907 (P : Nat → Prop) : Prop := ¬ P 19 → ¬ P 317 → ¬ P 318 → ¬ P 321 → ¬ P 322 → ¬ P 325 → ¬ P 326 → ¬ P 329 → ¬ P 330 → ¬ P 333 → ¬ P 334 → ¬ P 18 → ¬ P 17 → False
def C2911 (P : Nat → Prop) : Prop := ¬ P 32 → ¬ P 15 → ¬ P 25 → ¬ P 31 → P 34 → False
def C2912 (P : Nat → Prop) : Prop := ¬ P 28 → ¬ P 277 → ¬ P 281 → ¬ P 282 → ¬ P 285 → ¬ P 286 → ¬ P 289 → ¬ P 290 → ¬ P 293 → ¬ P 294 → ¬ P 385 → ¬ P 386 → ¬ P 389 → ¬ P 390 → ¬ P 393 → ¬ P 394 → ¬ P 15 → ¬ P 25 → ¬ P 12 → ¬ P 22 → False
def C2913 (P : Nat → Prop) : Prop := ¬ P 18 → ¬ P 201 → ¬ P 202 → ¬ P 205 → ¬ P 206 → ¬ P 209 → ¬ P 210 → ¬ P 213 → ¬ P 214 → ¬ P 277 → ¬ P 197 → ¬ P 281 → ¬ P 282 → ¬ P 285 → ¬ P 286 → ¬ P 289 → ¬ P 290 → ¬ P 293 → ¬ P 294 → ¬ P 15 → ¬ P 6 → ¬ P 12 → False
def C2914 (P : Nat → Prop) : Prop := P 86 → P 74 → ¬ P 27 → False
def C2915 (P : Nat → Prop) : Prop := P 82 → ¬ P 274 → ¬ P 258 → ¬ P 31 → False
def C2916 (P : Nat → Prop) : Prop := P 74 → ¬ P 82 → ¬ P 78 → ¬ P 27 → False
def C2917 (P : Nat → Prop) : Prop := P 70 → ¬ P 82 → ¬ P 78 → P 18 → ¬ P 75 → ¬ P 79 → ¬ P 83 → ¬ P 87 → ¬ P 93 → ¬ P 89 → ¬ P 85 → ¬ P 81 → ¬ P 77 → ¬ P 84 → ¬ P 91 → ¬ P 76 → ¬ P 80 → ¬ P 88 → ¬ P 92 → ¬ P 12 → ¬ P 16 → False
def C2918 (P : Nat → Prop) : Prop := P 66 → ¬ P 254 → ¬ P 31 → False
def C2919 (P : Nat → Prop) : Prop := P 38 → ¬ P 258 → ¬ P 58 → P 18 → ¬ P 31 → False
def C2920 (P : Nat → Prop) : Prop := P 62 → ¬ P 274 → ¬ P 258 → P 18 → ¬ P 273 → ¬ P 269 → ¬ P 265 → ¬ P 261 → ¬ P 257 → ¬ P 263 → ¬ P 267 → ¬ P 264 → ¬ P 271 → ¬ P 268 → ¬ P 272 → ¬ P 16 → ¬ P 14 → False
def C2921 (P : Nat → Prop) : Prop := ¬ P 258 → ¬ P 58 → P 18 → ¬ P 143 → ¬ P 147 → ¬ P 153 → ¬ P 149 → ¬ P 145 → ¬ P 141 → ¬ P 137 → ¬ P 148 → ¬ P 152 → ¬ P 144 → ¬ P 151 → ¬ P 9 → ¬ P 31 → False
def C2922 (P : Nat → Prop) : Prop := P 82 → ¬ P 238 → ¬ P 235 → ¬ P 239 → ¬ P 253 → ¬ P 249 → ¬ P 245 → ¬ P 241 → ¬ P 237 → ¬ P 243 → ¬ P 247 → ¬ P 9 → ¬ P 244 → ¬ P 251 → ¬ P 20 → ¬ P 236 → ¬ P 240 → ¬ P 248 → ¬ P 252 → ¬ P 8 → False
def C2923 (P : Nat → Prop) : Prop := P 74 → ¬ P 82 → P 18 → ¬ P 143 → ¬ P 147 → ¬ P 153 → ¬ P 149 → ¬ P 145 → ¬ P 141 → ¬ P 137 → ¬ P 136 → ¬ P 140 → ¬ P 135 → ¬ P 139 → ¬ P 148 → ¬ P 152 → ¬ P 144 → ¬ P 151 → ¬ P 27 → False
def C2924 (P : Nat → Prop) : Prop := P 78 → ¬ P 362 → ¬ P 358 → ¬ P 361 → ¬ P 373 → ¬ P 371 → ¬ P 369 → ¬ P 365 → ¬ P 357 → ¬ P 27 → False
def C2926 (P : Nat → Prop) : Prop := ¬ P 27 → ¬ P 10 → ¬ P 20 → ¬ P 257 → P 31 → False
def C2927 (P : Nat → Prop) : Prop := ¬ P 17 → ¬ P 189 → ¬ P 190 → ¬ P 193 → ¬ P 194 → ¬ P 8 → ¬ P 177 → ¬ P 178 → ¬ P 181 → ¬ P 182 → ¬ P 185 → ¬ P 186 → ¬ P 6 → ¬ P 4 → False
def C2928 (P : Nat → Prop) : Prop := ¬ P 9 → ¬ P 323 → ¬ P 327 → ¬ P 331 → ¬ P 315 → ¬ P 319 → ¬ P 328 → ¬ P 329 → ¬ P 330 → ¬ P 332 → ¬ P 316 → ¬ P 317 → ¬ P 318 → ¬ P 320 → ¬ P 321 → ¬ P 322 → ¬ P 324 → ¬ P 325 → ¬ P 326 → ¬ P 6 → ¬ P 428 → ¬ P 429 → ¬ P 430 → ¬ P 432 → ¬ P 416 → ¬ P 417 → ¬ P 418 → ¬ P 420 → ¬ P 421 → ¬ P 422 → ¬ P 424 → ¬ P 425 → ¬ P 426 → P 27 → False
def C2929 (P : Nat → Prop) : Prop := P 333 → P 9 → ¬ P 423 → ¬ P 431 → ¬ P 427 → ¬ P 415 → ¬ P 428 → ¬ P 429 → ¬ P 430 → ¬ P 419 → ¬ P 432 → ¬ P 416 → ¬ P 417 → ¬ P 418 → ¬ P 420 → ¬ P 421 → ¬ P 422 → ¬ P 424 → ¬ P 425 → ¬ P 426 → False
def C2930 (P : Nat → Prop) : Prop := P 17 → ¬ P 6 → ¬ P 428 → ¬ P 429 → ¬ P 430 → ¬ P 416 → ¬ P 417 → ¬ P 418 → ¬ P 420 → ¬ P 421 → ¬ P 422 → ¬ P 424 → ¬ P 425 → ¬ P 426 → P 27 → ¬ P 16 → P 34 → False
def C2932 (P : Nat → Prop) : Prop := ¬ P 17 → ¬ P 258 → ¬ P 10 → ¬ P 257 → P 31 → False
def C2933 (P : Nat → Prop) : Prop := P 17 → ¬ P 428 → ¬ P 429 → ¬ P 430 → ¬ P 416 → ¬ P 417 → ¬ P 418 → ¬ P 420 → ¬ P 421 → ¬ P 422 → ¬ P 424 → ¬ P 425 → ¬ P 426 → P 27 → ¬ P 16 → P 34 → False
def C2936 (P : Nat → Prop) : Prop := P 246 → ¬ P 66 → ¬ P 62 → ¬ P 29 → False
def C2937 (P : Nat → Prop) : Prop := P 70 → ¬ P 29 → False
def C2938 (P : Nat → Prop) : Prop := ¬ P 254 → P 258 → ¬ P 33 → False
def C2939 (P : Nat → Prop) : Prop := P 254 → ¬ P 33 → False
def C2940 (P : Nat → Prop) : Prop := P 38 → ¬ P 58 → ¬ P 33 → False
def C2941 (P : Nat → Prop) : Prop := P 62 → P 46 → ¬ P 33 → False
def C2942 (P : Nat → Prop) : Prop := ¬ P 58 → ¬ P 33 → False
def C2943 (P : Nat → Prop) : Prop := ¬ P 33 → False
def C2944 (P : Nat → Prop) : Prop := ¬ P 34 → False
def C2946 (P : Nat → Prop) : Prop := ¬ P 31 → P 58 → False
def C2947 (P : Nat → Prop) : Prop := P 238 → P 257 → False
def C2948 (P : Nat → Prop) : Prop := P 237 → P 257 → False
def C2949 (P : Nat → Prop) : Prop := P 257 → ¬ P 243 → ¬ P 247 → ¬ P 244 → ¬ P 251 → ¬ P 242 → ¬ P 246 → ¬ P 250 → ¬ P 11 → ¬ P 248 → ¬ P 252 → ¬ P 13 → P 32 → False
def C2951 (P : Nat → Prop) : Prop := ¬ P 27 → ¬ P 257 → ¬ P 10 → P 31 → False
def C2952 (P : Nat → Prop) : Prop := ¬ P 9 → ¬ P 17 → P 58 → False
def C2953 (P : Nat → Prop) : Prop := ¬ P 17 → P 58 → False
def C2954 (P : Nat → Prop) : Prop := P 24 → ¬ P 115 → ¬ P 119 → ¬ P 122 → ¬ P 124 → ¬ P 131 → ¬ P 123 → ¬ P 127 → ¬ P 126 → ¬ P 128 → ¬ P 132 → ¬ P 8 → ¬ P 117 → ¬ P 3 → ¬ P 118 → ¬ P 130 → False
def C2956 (P : Nat → Prop) : Prop := P 30 → ¬ P 254 → ¬ P 237 → ¬ P 238 → ¬ P 243 → ¬ P 244 → ¬ P 247 → ¬ P 248 → ¬ P 251 → ¬ P 252 → ¬ P 246 → ¬ P 242 → ¬ P 250 → ¬ P 235 → ¬ P 239 → ¬ P 13 → ¬ P 11 → False
def C2957 (P : Nat → Prop) : Prop := ¬ P 254 → ¬ P 237 → ¬ P 16 → ¬ P 238 → ¬ P 243 → ¬ P 244 → ¬ P 247 → ¬ P 248 → ¬ P 251 → ¬ P 252 → ¬ P 246 → ¬ P 242 → ¬ P 250 → ¬ P 13 → ¬ P 11 → ¬ P 10 → False
def C2959 (P : Nat → Prop) : Prop := ¬ P 238 → ¬ P 237 → ¬ P 243 → ¬ P 244 → ¬ P 247 → ¬ P 248 → ¬ P 251 → ¬ P 252 → ¬ P 246 → ¬ P 254 → ¬ P 242 → ¬ P 250 → ¬ P 13 → ¬ P 11 → ¬ P 10 → False
def C2960 (P : Nat → Prop) : Prop := ¬ P 26 → P 17 → False
def C2961 (P : Nat → Prop) : Prop := ¬ P 16 → ¬ P 157 → ¬ P 162 → ¬ P 169 → ¬ P 170 → ¬ P 173 → ¬ P 174 → ¬ P 7 → ¬ P 161 → ¬ P 165 → ¬ P 166 → ¬ P 5 → ¬ P 158 → ¬ P 4 → False
def C2962 (P : Nat → Prop) : Prop := ¬ P 23 → ¬ P 403 → ¬ P 411 → P 24 → ¬ P 414 → ¬ P 407 → P 25 → ¬ P 413 → ¬ P 409 → False
def C2963 (P : Nat → Prop) : Prop := P 23 → ¬ P 95 → ¬ P 99 → ¬ P 104 → ¬ P 111 → ¬ P 103 → ¬ P 107 → ¬ P 108 → ¬ P 112 → ¬ P 7 → ¬ P 2 → ¬ P 102 → ¬ P 97 → ¬ P 98 → False
def C2964 (P : Nat → Prop) : Prop := P 24 → P 25 → ¬ P 413 → ¬ P 409 → ¬ P 414 → ¬ P 23 → P 29 → False
def C2965 (P : Nat → Prop) : Prop := ¬ P 6 → ¬ P 24 → ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 23 → ¬ P 4 → ¬ P 5 → P 32 → ¬ P 7 → ¬ P 10 → ¬ P 11 → ¬ P 12 → ¬ P 13 → ¬ P 14 → ¬ P 8 → ¬ P 3 → P 17 → P 18 → P 19 → P 15 → ¬ P 21 → ¬ P 22 → ¬ P 20 → P 16 → P 25 → P 26 → P 27 → P 28 → P 29 → P 30 → P 31 → False
def C2968 (P : Nat → Prop) : Prop := ¬ P 24 → ¬ P 14 → P 15 → ¬ P 13 → ¬ P 10 → P 58 → False
def C2969 (P : Nat → Prop) : Prop := ¬ P 14 → P 15 → ¬ P 13 → ¬ P 10 → P 58 → False
def C2970 (P : Nat → Prop) : Prop := P 313 → P 413 → False
def C2971 (P : Nat → Prop) : Prop := P 15 → ¬ P 13 → ¬ P 10 → P 58 → False
def C2972 (P : Nat → Prop) : Prop := P 24 → ¬ P 137 → ¬ P 117 → ¬ P 15 → False
def C2973 (P : Nat → Prop) : Prop := ¬ P 22 → P 32 → ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 3 → ¬ P 4 → ¬ P 5 → ¬ P 6 → ¬ P 7 → ¬ P 8 → ¬ P 9 → ¬ P 10 → ¬ P 11 → ¬ P 12 → ¬ P 13 → ¬ P 14 → P 17 → P 18 → P 19 → P 16 → ¬ P 21 → ¬ P 20 → ¬ P 23 → ¬ P 15 → ¬ P 24 → P 26 → P 27 → P 28 → P 29 → P 30 → P 31 → False
def C2976 (P : Nat → Prop) : Prop := P 17 → ¬ P 16 → ¬ P 162 → ¬ P 9 → False
def C2977 (P : Nat → Prop) : Prop := ¬ P 17 → ¬ P 177 → ¬ P 181 → ¬ P 182 → ¬ P 185 → ¬ P 186 → ¬ P 189 → ¬ P 190 → ¬ P 193 → ¬ P 194 → P 31 → ¬ P 15 → False
def C2978 (P : Nat → Prop) : Prop := P 18 → P 31 → ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 3 → ¬ P 4 → ¬ P 5 → ¬ P 6 → ¬ P 7 → ¬ P 8 → ¬ P 9 → ¬ P 10 → ¬ P 11 → ¬ P 12 → ¬ P 13 → ¬ P 14 → P 17 → P 26 → P 19 → P 16 → ¬ P 21 → ¬ P 20 → ¬ P 23 → ¬ P 15 → ¬ P 24 → ¬ P 22 → P 32 → P 28 → P 29 → P 27 → False
def C2979 (P : Nat → Prop) : Prop := P 27 → P 28 → ¬ P 24 → ¬ P 15 → False
def C2980 (P : Nat → Prop) : Prop := P 31 → ¬ P 27 → ¬ P 15 → False
def C2981 (P : Nat → Prop) : Prop := P 254 → ¬ P 31 → ¬ P 21 → ¬ P 58 → ¬ P 9 → False
def C2984 (P : Nat → Prop) : Prop := P 70 → ¬ P 27 → ¬ P 15 → False
def C2985 (P : Nat → Prop) : Prop := P 82 → ¬ P 27 → ¬ P 15 → False
def C2987 (P : Nat → Prop) : Prop := P 28 → ¬ P 18 → ¬ P 197 → ¬ P 281 → ¬ P 282 → ¬ P 285 → ¬ P 286 → ¬ P 289 → ¬ P 290 → ¬ P 293 → ¬ P 294 → ¬ P 277 → ¬ P 15 → False
def C2988 (P : Nat → Prop) : Prop := ¬ P 28 → P 32 → ¬ P 27 → ¬ P 15 → False
def C2989 (P : Nat → Prop) : Prop := ¬ P 25 → P 32 → ¬ P 27 → ¬ P 15 → False
def C2990 (P : Nat → Prop) : Prop := P 32 → ¬ P 27 → ¬ P 15 → False
def C2991 (P : Nat → Prop) : Prop := ¬ P 27 → ¬ P 15 → False
def C2993 (P : Nat → Prop) : Prop := P 57 → ¬ P 15 → False
def C2994 (P : Nat → Prop) : Prop := P 61 → ¬ P 11 → ¬ P 0 → ¬ P 2 → ¬ P 5 → False
def C2995 (P : Nat → Prop) : Prop := P 65 → ¬ P 11 → ¬ P 0 → ¬ P 2 → ¬ P 5 → False
def C2996 (P : Nat → Prop) : Prop := P 69 → ¬ P 11 → ¬ P 0 → ¬ P 2 → ¬ P 5 → False
def C2997 (P : Nat → Prop) : Prop := ¬ P 21 → ¬ P 15 → False
def C2998 (P : Nat → Prop) : Prop := P 58 → ¬ P 15 → False
def C2999 (P : Nat → Prop) : Prop := ¬ P 15 → False
def C3000 (P : Nat → Prop) : Prop := ¬ P 25 → False
def C3001 (P : Nat → Prop) : Prop := ¬ P 18 → False
def C3002 (P : Nat → Prop) : Prop := P 287 → False
def C3003 (P : Nat → Prop) : Prop := ¬ P 28 → False
def C3004 (P : Nat → Prop) : Prop := P 387 → False
def C3005 (P : Nat → Prop) : Prop := ¬ P 19 → False
def C3006 (P : Nat → Prop) : Prop := P 331 → False
def C3007 (P : Nat → Prop) : Prop := P 327 → False
def C3008 (P : Nat → Prop) : Prop := ¬ P 32 → False
def C3009 (P : Nat → Prop) : Prop := ¬ P 29 → False
def C3010 (P : Nat → Prop) : Prop := P 427 → False
def C3011 (P : Nat → Prop) : Prop := P 311 → False
def C3012 (P : Nat → Prop) : Prop := P 307 → False
def C3014 (P : Nat → Prop) : Prop := P 407 → False
def C3015 (P : Nat → Prop) : Prop := P 98 → P 24 → ¬ P 117 → ¬ P 9 → False
def C3016 (P : Nat → Prop) : Prop := ¬ P 13 → P 17 → P 24 → P 27 → ¬ P 102 → ¬ P 21 → ¬ P 22 → ¬ P 9 → False
def C3017 (P : Nat → Prop) : Prop := P 17 → P 24 → P 27 → ¬ P 102 → ¬ P 21 → ¬ P 22 → ¬ P 9 → False
def C3018 (P : Nat → Prop) : Prop := P 24 → P 27 → ¬ P 102 → ¬ P 21 → ¬ P 22 → ¬ P 9 → False
def C3019 (P : Nat → Prop) : Prop := ¬ P 17 → ¬ P 177 → ¬ P 181 → ¬ P 182 → ¬ P 185 → ¬ P 186 → ¬ P 189 → ¬ P 190 → ¬ P 193 → ¬ P 194 → P 31 → ¬ P 10 → ¬ P 8 → False
def C3020 (P : Nat → Prop) : Prop := P 27 → ¬ P 102 → ¬ P 21 → ¬ P 22 → ¬ P 9 → False
def C3021 (P : Nat → Prop) : Prop := ¬ P 9 → P 62 → False
def C3022 (P : Nat → Prop) : Prop := ¬ P 27 → P 62 → False
def C3023 (P : Nat → Prop) : Prop := ¬ P 17 → ¬ P 117 → ¬ P 10 → ¬ P 181 → ¬ P 182 → ¬ P 185 → ¬ P 186 → ¬ P 189 → ¬ P 190 → ¬ P 193 → ¬ P 194 → ¬ P 8 → P 31 → False
def C3024 (P : Nat → Prop) : Prop := P 22 → ¬ P 393 → ¬ P 394 → ¬ P 21 → False
def C3025 (P : Nat → Prop) : Prop := P 24 → ¬ P 14 → ¬ P 97 → ¬ P 414 → ¬ P 117 → ¬ P 102 → ¬ P 8 → P 9 → False
def C3026 (P : Nat → Prop) : Prop := ¬ P 14 → ¬ P 8 → P 62 → False
def C3027 (P : Nat → Prop) : Prop := ¬ P 23 → P 14 → ¬ P 314 → ¬ P 414 → False
def C3028 (P : Nat → Prop) : Prop := ¬ P 13 → ¬ P 8 → P 62 → False
def C3029 (P : Nat → Prop) : Prop := ¬ P 22 → ¬ P 8 → P 62 → False
def C3030 (P : Nat → Prop) : Prop := ¬ P 8 → P 62 → False
def C3031 (P : Nat → Prop) : Prop := P 22 → ¬ P 20 → P 62 → False
def C3032 (P : Nat → Prop) : Prop := P 13 → P 16 → ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 3 → ¬ P 4 → ¬ P 5 → P 8 → P 9 → ¬ P 10 → ¬ P 11 → ¬ P 12 → ¬ P 6 → P 14 → P 31 → P 17 → ¬ P 20 → ¬ P 21 → ¬ P 22 → P 23 → P 24 → P 26 → P 27 → P 30 → False
def C3034 (P : Nat → Prop) : Prop := ¬ P 13 → ¬ P 20 → P 62 → False
def C3035 (P : Nat → Prop) : Prop := ¬ P 20 → P 62 → False
def C3036 (P : Nat → Prop) : Prop := P 21 → P 62 → False
def C3037 (P : Nat → Prop) : Prop := P 62 → False
def C3038 (P : Nat → Prop) : Prop := P 357 → ¬ P 321 → ¬ P 401 → ¬ P 393 → ¬ P 409 → ¬ P 333 → ¬ P 413 → P 20 → P 13 → P 21 → False
def C3039 (P : Nat → Prop) : Prop := P 157 → ¬ P 253 → ¬ P 249 → ¬ P 245 → ¬ P 250 → ¬ P 246 → ¬ P 242 → ¬ P 254 → ¬ P 238 → ¬ P 248 → ¬ P 244 → ¬ P 240 → ¬ P 236 → P 4 → P 2 → ¬ P 243 → ¬ P 251 → ¬ P 247 → ¬ P 235 → ¬ P 239 → ¬ P 252 → False
def C3040 (P : Nat → Prop) : Prop := P 161 → ¬ P 193 → ¬ P 177 → ¬ P 181 → ¬ P 190 → ¬ P 186 → ¬ P 194 → ¬ P 188 → ¬ P 184 → ¬ P 182 → ¬ P 180 → ¬ P 178 → ¬ P 176 → ¬ P 187 → ¬ P 183 → ¬ P 191 → ¬ P 192 → P 5 → False
def C3041 (P : Nat → Prop) : Prop := P 169 → ¬ P 193 → ¬ P 177 → ¬ P 181 → P 217 → ¬ P 190 → ¬ P 186 → ¬ P 194 → ¬ P 188 → ¬ P 184 → ¬ P 182 → ¬ P 180 → ¬ P 178 → ¬ P 176 → ¬ P 187 → ¬ P 175 → ¬ P 179 → ¬ P 183 → ¬ P 191 → ¬ P 192 → P 6 → False
def C3044 (P : Nat → Prop) : Prop := P 177 → ¬ P 325 → ¬ P 321 → ¬ P 333 → P 9 → P 16 → P 26 → False
def C3045 (P : Nat → Prop) : Prop := P 405 → ¬ P 373 → ¬ P 361 → ¬ P 357 → P 20 → P 21 → False
def C3050 (P : Nat → Prop) : Prop := P 317 → ¬ P 321 → ¬ P 393 → ¬ P 409 → ¬ P 333 → ¬ P 413 → P 10 → False
def C3053 (P : Nat → Prop) : Prop := ¬ P 193 → P 2 → P 321 → P 313 → P 4 → False
def C3054 (P : Nat → Prop) : Prop := P 193 → ¬ P 197 → ¬ P 201 → ¬ P 205 → P 5 → False
def C3055 (P : Nat → Prop) : Prop := P 321 → P 313 → P 4 → False
def C3056 (P : Nat → Prop) : Prop := P 157 → ¬ P 2 → P 313 → P 4 → False
def C3057 (P : Nat → Prop) : Prop := P 253 → ¬ P 177 → ¬ P 181 → ¬ P 193 → P 313 → P 4 → False
def C3058 (P : Nat → Prop) : Prop := P 185 → ¬ P 177 → ¬ P 181 → ¬ P 193 → ¬ P 157 → P 313 → P 4 → False
def C3059 (P : Nat → Prop) : Prop := ¬ P 177 → ¬ P 181 → ¬ P 193 → ¬ P 157 → P 313 → P 4 → False
def C3060 (P : Nat → Prop) : Prop := P 177 → P 313 → P 4 → False
def C3061 (P : Nat → Prop) : Prop := P 181 → ¬ P 317 → ¬ P 321 → ¬ P 333 → P 16 → False
def C3062 (P : Nat → Prop) : Prop := P 329 → ¬ P 273 → ¬ P 265 → P 10 → False
def C3063 (P : Nat → Prop) : Prop := P 193 → P 313 → P 4 → False
def C3064 (P : Nat → Prop) : Prop := P 313 → P 4 → False
def C3065 (P : Nat → Prop) : Prop := P 245 → ¬ P 177 → ¬ P 181 → ¬ P 193 → P 4 → False
def C3066 (P : Nat → Prop) : Prop := P 249 → ¬ P 177 → ¬ P 181 → ¬ P 193 → P 4 → False
def C3067 (P : Nat → Prop) : Prop := P 253 → ¬ P 177 → ¬ P 181 → ¬ P 193 → P 4 → False
def C3068 (P : Nat → Prop) : Prop := P 157 → ¬ P 253 → ¬ P 249 → ¬ P 245 → P 4 → False
def C3069 (P : Nat → Prop) : Prop := P 185 → ¬ P 177 → ¬ P 181 → ¬ P 193 → P 4 → False
def C3070 (P : Nat → Prop) : Prop := ¬ P 177 → ¬ P 181 → ¬ P 193 → P 4 → False
def C3073 (P : Nat → Prop) : Prop := P 409 → ¬ P 433 → P 317 → P 26 → False
def C3074 (P : Nat → Prop) : Prop := P 413 → P 237 → ¬ P 433 → P 317 → P 20 → False
def C3076 (P : Nat → Prop) : Prop := P 405 → ¬ P 433 → P 317 → P 20 → False
def C3079 (P : Nat → Prop) : Prop := P 93 → ¬ P 61 → ¬ P 65 → ¬ P 69 → ¬ P 70 → ¬ P 56 → ¬ P 60 → ¬ P 64 → ¬ P 66 → ¬ P 55 → ¬ P 59 → ¬ P 63 → ¬ P 71 → ¬ P 72 → ¬ P 58 → ¬ P 68 → ¬ P 57 → ¬ P 67 → False
def C3080 (P : Nat → Prop) : Prop := ¬ P 0 → ¬ P 81 → P 2 → ¬ P 58 → ¬ P 68 → ¬ P 57 → ¬ P 84 → P 3 → P 4 → False
def C3084 (P : Nat → Prop) : Prop := P 69 → ¬ P 97 → ¬ P 106 → ¬ P 102 → ¬ P 114 → ¬ P 112 → ¬ P 111 → ¬ P 110 → ¬ P 108 → ¬ P 107 → ¬ P 104 → ¬ P 103 → ¬ P 100 → ¬ P 99 → ¬ P 98 → ¬ P 96 → ¬ P 95 → P 7 → P 10 → False
def C3088 (P : Nat → Prop) : Prop := ¬ P 0 → ¬ P 81 → P 4 → ¬ P 58 → ¬ P 68 → ¬ P 57 → P 2 → False
def C3091 (P : Nat → Prop) : Prop := P 61 → P 105 → ¬ P 77 → ¬ P 81 → P 0 → P 1 → P 2 → P 10 → False
def C3093 (P : Nat → Prop) : Prop := P 65 → P 0 → P 1 → P 2 → P 10 → False
def C3098 (P : Nat → Prop) : Prop := ¬ P 0 → P 2 → P 10 → False
def C3099 (P : Nat → Prop) : Prop := ¬ P 69 → ¬ P 61 → ¬ P 77 → ¬ P 57 → ¬ P 81 → P 2 → P 10 → False
def C3100 (P : Nat → Prop) : Prop := P 69 → P 2 → P 10 → False
def C3101 (P : Nat → Prop) : Prop := P 253 → ¬ P 49 → ¬ P 53 → ¬ P 41 → ¬ P 54 → ¬ P 50 → ¬ P 48 → ¬ P 46 → ¬ P 44 → ¬ P 42 → ¬ P 40 → ¬ P 38 → ¬ P 36 → ¬ P 47 → ¬ P 52 → ¬ P 43 → ¬ P 51 → ¬ P 35 → ¬ P 39 → P 7 → P 21 → False
def C3102 (P : Nat → Prop) : Prop := ¬ P 77 → ¬ P 57 → ¬ P 81 → P 2 → P 10 → False
def C3103 (P : Nat → Prop) : Prop := ¬ P 57 → ¬ P 81 → P 2 → P 10 → False
def C3104 (P : Nat → Prop) : Prop := P 57 → P 2 → P 10 → False
def C3105 (P : Nat → Prop) : Prop := P 2 → P 10 → False
def C3106 (P : Nat → Prop) : Prop := P 81 → P 10 → False
def C3107 (P : Nat → Prop) : Prop := P 3 → P 8 → P 10 → False
def C3110 (P : Nat → Prop) : Prop := P 317 → P 237 → P 20 → False
def C3113 (P : Nat → Prop) : Prop := P 329 → ¬ P 273 → P 10 → False
def C3116 (P : Nat → Prop) : Prop := P 321 → P 193 → P 10 → False
def C3117 (P : Nat → Prop) : Prop := ¬ P 5 → P 9 → P 6 → ¬ P 209 → ¬ P 213 → ¬ P 214 → False
def C3119 (P : Nat → Prop) : Prop := ¬ P 4 → P 193 → P 10 → False
def C3120 (P : Nat → Prop) : Prop := P 429 → P 193 → P 10 → False
def C3121 (P : Nat → Prop) : Prop := P 421 → ¬ P 197 → ¬ P 333 → P 193 → P 10 → False
def C3122 (P : Nat → Prop) : Prop := P 205 → ¬ P 333 → P 193 → P 10 → False
def C3123 (P : Nat → Prop) : Prop := ¬ P 197 → P 161 → P 193 → P 10 → False
def C3124 (P : Nat → Prop) : Prop := P 161 → P 193 → P 10 → False
def C3125 (P : Nat → Prop) : Prop := P 197 → P 165 → P 193 → P 10 → False
def C3126 (P : Nat → Prop) : Prop := P 165 → P 193 → P 10 → False
def C3127 (P : Nat → Prop) : Prop := ¬ P 197 → P 193 → P 10 → False
def C3128 (P : Nat → Prop) : Prop := P 193 → P 10 → False
def C3130 (P : Nat → Prop) : Prop := P 393 → ¬ P 305 → P 317 → P 9 → P 10 → False
def C3132 (P : Nat → Prop) : Prop := P 329 → P 405 → P 8 → P 10 → False
def C3133 (P : Nat → Prop) : Prop := P 333 → P 10 → False
def C3135 (P : Nat → Prop) : Prop := P 6 → ¬ P 177 → P 8 → ¬ P 181 → P 10 → False
def C3136 (P : Nat → Prop) : Prop := P 297 → P 273 → ¬ P 289 → P 11 → False
def C3137 (P : Nat → Prop) : Prop := P 301 → P 329 → P 10 → False
def C3138 (P : Nat → Prop) : Prop := P 7 → ¬ P 225 → ¬ P 217 → ¬ P 221 → ¬ P 233 → P 8 → ¬ P 229 → ¬ P 234 → False
def C3139 (P : Nat → Prop) : Prop := P 397 → ¬ P 233 → ¬ P 3 → P 8 → ¬ P 229 → ¬ P 234 → False
def C3140 (P : Nat → Prop) : Prop := P 8 → P 329 → P 10 → False
def C3141 (P : Nat → Prop) : Prop := P 44 → ¬ P 72 → P 329 → P 10 → False
def C3142 (P : Nat → Prop) : Prop := P 52 → ¬ P 84 → P 329 → P 10 → False
def C3143 (P : Nat → Prop) : Prop := P 72 → ¬ P 84 → P 329 → P 10 → False
def C3144 (P : Nat → Prop) : Prop := P 237 → ¬ P 345 → ¬ P 353 → ¬ P 349 → P 20 → False
def C3145 (P : Nat → Prop) : Prop := P 241 → ¬ P 84 → P 369 → P 329 → P 10 → False
def C3146 (P : Nat → Prop) : Prop := P 401 → P 9 → P 329 → ¬ P 181 → P 10 → False
def C3147 (P : Nat → Prop) : Prop := P 409 → P 9 → P 329 → P 10 → False
def C3148 (P : Nat → Prop) : Prop := P 413 → P 9 → P 329 → P 10 → False
def C3149 (P : Nat → Prop) : Prop := P 241 → P 369 → P 329 → P 10 → False
def C3150 (P : Nat → Prop) : Prop := P 84 → ¬ P 417 → ¬ P 433 → ¬ P 429 → P 10 → False
def C3151 (P : Nat → Prop) : Prop := P 9 → P 329 → ¬ P 181 → P 10 → False
def C3152 (P : Nat → Prop) : Prop := P 48 → ¬ P 72 → ¬ P 103 → ¬ P 107 → ¬ P 111 → ¬ P 67 → ¬ P 55 → ¬ P 59 → ¬ P 56 → ¬ P 60 → ¬ P 63 → ¬ P 96 → ¬ P 100 → ¬ P 95 → ¬ P 99 → ¬ P 71 → P 10 → False
def C3153 (P : Nat → Prop) : Prop := P 43 → P 369 → P 329 → P 10 → False
def C3154 (P : Nat → Prop) : Prop := P 47 → P 369 → P 329 → P 10 → False
def C3155 (P : Nat → Prop) : Prop := P 48 → ¬ P 103 → ¬ P 107 → ¬ P 111 → P 329 → P 10 → False
def C3156 (P : Nat → Prop) : Prop := P 52 → P 329 → P 10 → False
def C3157 (P : Nat → Prop) : Prop := P 44 → P 329 → P 10 → False
def C3158 (P : Nat → Prop) : Prop := P 43 → P 329 → P 10 → False
def C3159 (P : Nat → Prop) : Prop := P 329 → ¬ P 181 → P 10 → False
def C3160 (P : Nat → Prop) : Prop := ¬ P 7 → ¬ P 5 → ¬ P 64 → P 47 → P 325 → P 10 → False
def C3161 (P : Nat → Prop) : Prop := ¬ P 5 → ¬ P 64 → P 47 → P 325 → P 10 → False
def C3162 (P : Nat → Prop) : Prop := P 5 → ¬ P 4 → ¬ P 181 → P 10 → False
def C3163 (P : Nat → Prop) : Prop := P 8 → ¬ P 337 → ¬ P 341 → P 313 → P 273 → P 20 → False
def C3164 (P : Nat → Prop) : Prop := P 47 → ¬ P 5 → P 325 → P 10 → False
def C3165 (P : Nat → Prop) : Prop := P 345 → P 237 → ¬ P 77 → ¬ P 78 → ¬ P 82 → ¬ P 93 → ¬ P 75 → ¬ P 79 → ¬ P 76 → ¬ P 80 → ¬ P 87 → ¬ P 83 → ¬ P 91 → ¬ P 84 → P 10 → False
def C3166 (P : Nat → Prop) : Prop := P 52 → ¬ P 77 → ¬ P 78 → ¬ P 82 → ¬ P 93 → ¬ P 75 → ¬ P 79 → ¬ P 76 → ¬ P 80 → ¬ P 87 → ¬ P 83 → ¬ P 91 → ¬ P 84 → P 10 → False
def C3167 (P : Nat → Prop) : Prop := P 237 → ¬ P 77 → ¬ P 78 → ¬ P 82 → ¬ P 93 → ¬ P 75 → ¬ P 79 → ¬ P 76 → ¬ P 80 → ¬ P 87 → ¬ P 83 → ¬ P 91 → P 64 → ¬ P 51 → ¬ P 7 → ¬ P 44 → ¬ P 47 → ¬ P 35 → ¬ P 39 → ¬ P 36 → ¬ P 40 → P 10 → False
def C3168 (P : Nat → Prop) : Prop := ¬ P 8 → P 64 → ¬ P 7 → ¬ P 44 → ¬ P 47 → ¬ P 4 → ¬ P 245 → P 277 → P 273 → ¬ P 357 → P 10 → False
def C3169 (P : Nat → Prop) : Prop := P 8 → ¬ P 7 → ¬ P 233 → ¬ P 229 → ¬ P 225 → ¬ P 234 → False
def C3170 (P : Nat → Prop) : Prop := P 48 → ¬ P 84 → ¬ P 77 → ¬ P 78 → ¬ P 82 → ¬ P 93 → ¬ P 75 → ¬ P 79 → ¬ P 76 → ¬ P 80 → ¬ P 64 → ¬ P 87 → ¬ P 83 → ¬ P 91 → ¬ P 67 → ¬ P 63 → ¬ P 71 → ¬ P 5 → P 10 → False
def C3171 (P : Nat → Prop) : Prop := P 43 → P 9 → ¬ P 7 → P 325 → P 10 → False
def C3172 (P : Nat → Prop) : Prop := P 52 → ¬ P 64 → ¬ P 67 → ¬ P 63 → ¬ P 71 → ¬ P 5 → P 10 → False
def C3173 (P : Nat → Prop) : Prop := P 9 → ¬ P 7 → ¬ P 44 → ¬ P 5 → P 325 → P 10 → False
def C3174 (P : Nat → Prop) : Prop := P 48 → ¬ P 111 → ¬ P 136 → ¬ P 140 → ¬ P 135 → ¬ P 139 → ¬ P 77 → ¬ P 78 → ¬ P 82 → ¬ P 141 → ¬ P 142 → ¬ P 153 → ¬ P 154 → ¬ P 137 → ¬ P 138 → ¬ P 93 → ¬ P 75 → ¬ P 79 → ¬ P 76 → ¬ P 80 → ¬ P 64 → ¬ P 87 → ¬ P 107 → ¬ P 83 → ¬ P 91 → ¬ P 67 → ¬ P 63 → ¬ P 71 → ¬ P 7 → ¬ P 5 → P 10 → False
def C3175 (P : Nat → Prop) : Prop := ¬ P 7 → ¬ P 44 → ¬ P 5 → P 325 → P 10 → False
def C3176 (P : Nat → Prop) : Prop := P 7 → P 325 → P 10 → False
def C3177 (P : Nat → Prop) : Prop := ¬ P 321 → ¬ P 317 → P 10 → False
def C3178 (P : Nat → Prop) : Prop := P 273 → ¬ P 8 → ¬ P 7 → P 44 → P 10 → False
def C3179 (P : Nat → Prop) : Prop := P 83 → ¬ P 128 → ¬ P 8 → ¬ P 4 → P 44 → ¬ P 181 → P 10 → False
def C3180 (P : Nat → Prop) : Prop := P 269 → ¬ P 237 → P 10 → False
def C3181 (P : Nat → Prop) : Prop := P 265 → ¬ P 297 → ¬ P 305 → ¬ P 309 → P 13 → False
def C3182 (P : Nat → Prop) : Prop := P 87 → ¬ P 184 → ¬ P 175 → ¬ P 179 → ¬ P 176 → ¬ P 180 → ¬ P 6 → ¬ P 4 → P 44 → ¬ P 181 → P 10 → False
def C3183 (P : Nat → Prop) : Prop := ¬ P 8 → ¬ P 7 → P 44 → P 321 → P 10 → False
def C3184 (P : Nat → Prop) : Prop := P 301 → P 321 → P 10 → False
def C3185 (P : Nat → Prop) : Prop := ¬ P 8 → P 273 → P 44 → P 10 → False
def C3186 (P : Nat → Prop) : Prop := P 273 → P 44 → P 321 → P 10 → False
def C3187 (P : Nat → Prop) : Prop := ¬ P 72 → ¬ P 63 → ¬ P 61 → ¬ P 57 → ¬ P 69 → ¬ P 68 → ¬ P 56 → ¬ P 60 → ¬ P 59 → ¬ P 65 → ¬ P 74 → ¬ P 55 → ¬ P 67 → ¬ P 66 → ¬ P 70 → ¬ P 71 → ¬ P 64 → ¬ P 58 → ¬ P 73 → False
def C3233 (P : Nat → Prop) : Prop := ¬ P 289 → ¬ P 277 → ¬ P 290 → ¬ P 285 → ¬ P 279 → ¬ P 280 → ¬ P 275 → ¬ P 276 → ¬ P 282 → ¬ P 281 → ¬ P 278 → ¬ P 292 → ¬ P 291 → ¬ P 283 → ¬ P 293 → ¬ P 284 → ¬ P 286 → ¬ P 288 → ¬ P 294 → False
def C3234 (P : Nat → Prop) : Prop := P 275 → P 11 → P 12 → False
def C3235 (P : Nat → Prop) : Prop := P 276 → P 12 → P 11 → False
def C3236 (P : Nat → Prop) : Prop := P 278 → P 12 → P 11 → False
def C3237 (P : Nat → Prop) : Prop := P 279 → P 11 → P 12 → False
def C3238 (P : Nat → Prop) : Prop := P 280 → P 12 → P 11 → False
def C3239 (P : Nat → Prop) : Prop := P 282 → P 12 → P 11 → False
def C3241 (P : Nat → Prop) : Prop := P 284 → P 12 → P 11 → False
def C3242 (P : Nat → Prop) : Prop := P 286 → P 12 → P 11 → False
def C3243 (P : Nat → Prop) : Prop := P 288 → P 12 → P 11 → False
def C3244 (P : Nat → Prop) : Prop := P 290 → P 12 → P 11 → False
def C3247 (P : Nat → Prop) : Prop := P 294 → P 11 → P 12 → False
def C3248 (P : Nat → Prop) : Prop := ¬ P 313 → ¬ P 301 → ¬ P 302 → ¬ P 309 → ¬ P 303 → ¬ P 300 → ¬ P 295 → ¬ P 296 → ¬ P 299 → ¬ P 308 → ¬ P 304 → ¬ P 305 → ¬ P 306 → ¬ P 297 → ¬ P 310 → ¬ P 298 → ¬ P 312 → ¬ P 314 → False
def C3249 (P : Nat → Prop) : Prop := P 295 → P 13 → P 14 → False
def C3250 (P : Nat → Prop) : Prop := P 296 → P 13 → P 14 → False
def C3251 (P : Nat → Prop) : Prop := P 298 → P 13 → P 14 → False
def C3252 (P : Nat → Prop) : Prop := P 299 → P 13 → P 14 → False
def C3253 (P : Nat → Prop) : Prop := P 300 → P 13 → P 14 → False
def C3254 (P : Nat → Prop) : Prop := P 302 → P 13 → P 14 → False
def C3256 (P : Nat → Prop) : Prop := P 304 → P 13 → P 14 → False
def C3257 (P : Nat → Prop) : Prop := P 306 → P 13 → P 14 → False
def C3258 (P : Nat → Prop) : Prop := P 308 → P 13 → P 14 → False
def C3259 (P : Nat → Prop) : Prop := P 310 → P 13 → P 14 → False
def C3261 (P : Nat → Prop) : Prop := P 314 → P 13 → P 14 → False
def C3262 (P : Nat → Prop) : Prop := ¬ P 329 → ¬ P 325 → ¬ P 322 → ¬ P 321 → ¬ P 315 → ¬ P 323 → ¬ P 319 → ¬ P 334 → ¬ P 328 → ¬ P 332 → ¬ P 326 → ¬ P 318 → ¬ P 333 → ¬ P 317 → ¬ P 330 → ¬ P 320 → ¬ P 324 → ¬ P 316 → False
def C3276 (P : Nat → Prop) : Prop := ¬ P 385 → ¬ P 389 → ¬ P 378 → ¬ P 386 → ¬ P 394 → ¬ P 380 → ¬ P 375 → ¬ P 376 → ¬ P 379 → ¬ P 383 → ¬ P 382 → ¬ P 381 → ¬ P 377 → ¬ P 384 → ¬ P 393 → ¬ P 390 → ¬ P 391 → ¬ P 392 → ¬ P 388 → False
def C3277 (P : Nat → Prop) : Prop := P 375 → P 21 → P 22 → False
def C3278 (P : Nat → Prop) : Prop := P 376 → P 21 → P 22 → False
def C3279 (P : Nat → Prop) : Prop := P 378 → P 21 → P 22 → False
def C3280 (P : Nat → Prop) : Prop := P 379 → P 21 → P 22 → False
def C3281 (P : Nat → Prop) : Prop := P 380 → P 21 → P 22 → False
def C3282 (P : Nat → Prop) : Prop := P 382 → P 21 → P 22 → False
def C3284 (P : Nat → Prop) : Prop := P 384 → P 21 → P 22 → False
def C3285 (P : Nat → Prop) : Prop := P 386 → P 21 → P 22 → False
def C3286 (P : Nat → Prop) : Prop := P 388 → P 21 → P 22 → False
def C3287 (P : Nat → Prop) : Prop := P 390 → P 21 → P 22 → False
def C3290 (P : Nat → Prop) : Prop := P 394 → P 21 → P 22 → False
def C3291 (P : Nat → Prop) : Prop := ¬ P 401 → ¬ P 405 → ¬ P 398 → ¬ P 402 → ¬ P 399 → ¬ P 400 → ¬ P 395 → ¬ P 396 → ¬ P 403 → ¬ P 404 → ¬ P 409 → ¬ P 413 → ¬ P 408 → ¬ P 397 → ¬ P 410 → ¬ P 411 → ¬ P 412 → ¬ P 406 → ¬ P 414 → False
def C3292 (P : Nat → Prop) : Prop := P 395 → P 23 → P 24 → False
def C3293 (P : Nat → Prop) : Prop := P 396 → P 23 → P 24 → False
def C3294 (P : Nat → Prop) : Prop := P 398 → P 23 → P 24 → False
def C3295 (P : Nat → Prop) : Prop := P 399 → P 23 → P 24 → False
def C3296 (P : Nat → Prop) : Prop := P 400 → P 23 → P 24 → False
def C3297 (P : Nat → Prop) : Prop := P 402 → P 23 → P 24 → False
def C3299 (P : Nat → Prop) : Prop := P 404 → P 23 → P 24 → False
def C3300 (P : Nat → Prop) : Prop := P 406 → P 23 → P 24 → False
def C3301 (P : Nat → Prop) : Prop := P 408 → P 23 → P 24 → False
def C3302 (P : Nat → Prop) : Prop := P 410 → P 23 → P 24 → False
def C3305 (P : Nat → Prop) : Prop := P 414 → P 23 → P 24 → False
def C3306 (P : Nat → Prop) : Prop := ¬ P 421 → ¬ P 429 → ¬ P 418 → ¬ P 434 → ¬ P 419 → ¬ P 420 → ¬ P 415 → ¬ P 416 → ¬ P 424 → ¬ P 425 → ¬ P 426 → ¬ P 417 → ¬ P 428 → ¬ P 433 → ¬ P 430 → ¬ P 422 → ¬ P 432 → ¬ P 431 → ¬ P 423 → False
def C3307 (P : Nat → Prop) : Prop := P 415 → P 26 → P 27 → False
def C3308 (P : Nat → Prop) : Prop := P 416 → P 26 → P 27 → False
def C3309 (P : Nat → Prop) : Prop := P 418 → P 26 → P 27 → False
def C3310 (P : Nat → Prop) : Prop := P 26 → P 419 → P 27 → False
def C3311 (P : Nat → Prop) : Prop := P 420 → P 26 → P 27 → False
def C3312 (P : Nat → Prop) : Prop := P 422 → P 26 → P 27 → False
def C3313 (P : Nat → Prop) : Prop := P 423 → P 26 → P 27 → False
def C3314 (P : Nat → Prop) : Prop := P 424 → P 26 → P 27 → False
def C3315 (P : Nat → Prop) : Prop := P 426 → P 26 → P 27 → False
def C3316 (P : Nat → Prop) : Prop := P 428 → P 26 → P 27 → False
def C3317 (P : Nat → Prop) : Prop := P 430 → P 26 → P 27 → False
def C3318 (P : Nat → Prop) : Prop := P 431 → P 26 → P 27 → False
def C3320 (P : Nat → Prop) : Prop := P 434 → P 26 → P 27 → False
def C3337 (P : Nat → Prop) : Prop := P 16 → ¬ P 24 → ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 23 → ¬ P 4 → ¬ P 5 → ¬ P 7 → ¬ P 10 → ¬ P 11 → ¬ P 12 → ¬ P 13 → ¬ P 14 → ¬ P 8 → ¬ P 3 → P 17 → P 26 → ¬ P 6 → ¬ P 21 → ¬ P 20 → ¬ P 22 → P 27 → P 30 → P 31 → False
def C3338 (P : Nat → Prop) : Prop := ¬ P 12 → ¬ P 13 → ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 3 → ¬ P 4 → ¬ P 5 → ¬ P 6 → ¬ P 7 → ¬ P 10 → ¬ P 11 → P 16 → ¬ P 22 → P 9 → P 30 → P 17 → ¬ P 20 → ¬ P 21 → P 14 → ¬ P 8 → P 24 → P 26 → P 27 → P 23 → P 31 → False
def C3339 (P : Nat → Prop) : Prop := ¬ P 12 → P 16 → ¬ P 0 → ¬ P 1 → ¬ P 2 → ¬ P 3 → ¬ P 4 → ¬ P 5 → ¬ P 6 → ¬ P 7 → ¬ P 10 → ¬ P 11 → ¬ P 22 → P 9 → ¬ P 8 → P 14 → P 17 → ¬ P 20 → ¬ P 21 → P 13 → P 23 → P 24 → P 26 → P 27 → P 30 → P 31 → False
def C3349 (P : Nat → Prop) : Prop := P 337 → P 433 → False
def C3350 (P : Nat → Prop) : Prop := P 433 → P 237 → False
def C3352 (P : Nat → Prop) : Prop := P 27 → P 432 → False
def C3355 (P : Nat → Prop) : Prop := P 357 → P 429 → False
def C3356 (P : Nat → Prop) : Prop := P 429 → P 257 → False
def C3360 (P : Nat → Prop) : Prop := P 389 → P 425 → False
def C3366 (P : Nat → Prop) : Prop := P 421 → P 361 → False
def C3371 (P : Nat → Prop) : Prop := P 365 → P 413 → False
def C3372 (P : Nat → Prop) : Prop := P 412 → P 24 → False
def C3373 (P : Nat → Prop) : Prop := P 411 → P 24 → False
def C3375 (P : Nat → Prop) : Prop := P 409 → ¬ P 23 → False
def C3378 (P : Nat → Prop) : Prop := P 403 → P 24 → False
def C3383 (P : Nat → Prop) : Prop := P 393 → P 373 → False
def C3384 (P : Nat → Prop) : Prop := P 392 → P 22 → False
def C3385 (P : Nat → Prop) : Prop := P 391 → P 22 → False
def C3387 (P : Nat → Prop) : Prop := P 390 → ¬ P 21 → False
def C3390 (P : Nat → Prop) : Prop := P 389 → ¬ P 21 → False
def C3391 (P : Nat → Prop) : Prop := P 388 → ¬ P 21 → False
def C3394 (P : Nat → Prop) : Prop := P 383 → P 22 → False
def C3395 (P : Nat → Prop) : Prop := P 379 → P 22 → False
def C3396 (P : Nat → Prop) : Prop := P 375 → P 22 → False
def C3397 (P : Nat → Prop) : Prop := P 369 → P 353 → False
def C3403 (P : Nat → Prop) : Prop := P 334 → ¬ P 17 → False
def C3408 (P : Nat → Prop) : Prop := P 333 → ¬ P 17 → False
def C3410 (P : Nat → Prop) : Prop := P 332 → ¬ P 17 → False
def C3411 (P : Nat → Prop) : Prop := P 330 → ¬ P 16 → False
def C3413 (P : Nat → Prop) : Prop := P 329 → ¬ P 16 → False
def C3414 (P : Nat → Prop) : Prop := P 328 → ¬ P 16 → False
def C3415 (P : Nat → Prop) : Prop := P 326 → ¬ P 17 → False
def C3419 (P : Nat → Prop) : Prop := P 325 → ¬ P 17 → False
def C3422 (P : Nat → Prop) : Prop := P 322 → ¬ P 17 → False
def C3424 (P : Nat → Prop) : Prop := P 321 → P 309 → False
def C3425 (P : Nat → Prop) : Prop := P 321 → P 261 → False
def C3426 (P : Nat → Prop) : Prop := P 321 → P 181 → False
def C3427 (P : Nat → Prop) : Prop := P 321 → ¬ P 17 → False
def C3430 (P : Nat → Prop) : Prop := P 318 → ¬ P 16 → False
def C3431 (P : Nat → Prop) : Prop := P 317 → ¬ P 16 → False
def C3432 (P : Nat → Prop) : Prop := P 315 → P 258 → False
def C3436 (P : Nat → Prop) : Prop := P 312 → P 14 → False
def C3437 (P : Nat → Prop) : Prop := P 312 → ¬ P 14 → False
def C3438 (P : Nat → Prop) : Prop := P 310 → ¬ P 13 → False
def C3439 (P : Nat → Prop) : Prop := P 309 → ¬ P 13 → False
def C3440 (P : Nat → Prop) : Prop := P 308 → ¬ P 13 → False
def C3441 (P : Nat → Prop) : Prop := P 306 → ¬ P 14 → False
def C3442 (P : Nat → Prop) : Prop := P 306 → ¬ P 13 → False
def C3443 (P : Nat → Prop) : Prop := P 305 → P 265 → False
def C3445 (P : Nat → Prop) : Prop := P 305 → ¬ P 14 → False
def C3446 (P : Nat → Prop) : Prop := P 305 → ¬ P 13 → False
def C3447 (P : Nat → Prop) : Prop := P 303 → P 14 → False
def C3448 (P : Nat → Prop) : Prop := P 302 → ¬ P 14 → False
def C3449 (P : Nat → Prop) : Prop := P 302 → ¬ P 13 → False
def C3452 (P : Nat → Prop) : Prop := P 301 → ¬ P 14 → False
def C3453 (P : Nat → Prop) : Prop := P 301 → ¬ P 13 → False
def C3454 (P : Nat → Prop) : Prop := P 299 → P 14 → False
def C3455 (P : Nat → Prop) : Prop := P 298 → ¬ P 13 → False
def C3457 (P : Nat → Prop) : Prop := P 297 → ¬ P 13 → False
def C3458 (P : Nat → Prop) : Prop := P 295 → P 14 → False
def C3459 (P : Nat → Prop) : Prop := P 294 → P 273 → False
def C3460 (P : Nat → Prop) : Prop := P 293 → P 273 → False
def C3461 (P : Nat → Prop) : Prop := P 292 → P 12 → False
def C3462 (P : Nat → Prop) : Prop := P 291 → P 12 → False
def C3463 (P : Nat → Prop) : Prop := P 290 → ¬ P 11 → False
def C3464 (P : Nat → Prop) : Prop := P 289 → P 273 → False
def C3466 (P : Nat → Prop) : Prop := P 288 → ¬ P 11 → False
def C3469 (P : Nat → Prop) : Prop := P 283 → P 12 → False
def C3473 (P : Nat → Prop) : Prop := P 279 → P 12 → False
def C3475 (P : Nat → Prop) : Prop := P 275 → P 12 → False
def C3476 (P : Nat → Prop) : Prop := P 273 → P 249 → False
def C3481 (P : Nat → Prop) : Prop := P 258 → P 238 → False
def C3482 (P : Nat → Prop) : Prop := P 257 → ¬ P 30 → False
def C3496 (P : Nat → Prop) : Prop := P 229 → ¬ P 7 → False
def C3504 (P : Nat → Prop) : Prop := P 225 → ¬ P 7 → False
def C3552 (P : Nat → Prop) : Prop := P 190 → P 170 → False
def C3553 (P : Nat → Prop) : Prop := P 190 → P 66 → False
def C3556 (P : Nat → Prop) : Prop := P 188 → P 64 → False
def C3561 (P : Nat → Prop) : Prop := P 183 → P 103 → False
def C3569 (P : Nat → Prop) : Prop := P 154 → ¬ P 3 → False
def C3572 (P : Nat → Prop) : Prop := P 153 → ¬ P 3 → False
def C3597 (P : Nat → Prop) : Prop := P 142 → ¬ P 3 → False
def C3598 (P : Nat → Prop) : Prop := P 141 → ¬ P 3 → False
def C3599 (P : Nat → Prop) : Prop := P 138 → ¬ P 3 → False
def C3601 (P : Nat → Prop) : Prop := P 137 → ¬ P 3 → False
def C3616 (P : Nat → Prop) : Prop := P 261 → P 433 → ¬ P 2 → False
def C3617 (P : Nat → Prop) : Prop := P 433 → P 257 → False
def C3622 (P : Nat → Prop) : Prop := P 265 → P 413 → ¬ P 5 → False
def C3624 (P : Nat → Prop) : Prop := P 409 → P 9 → P 313 → False
def C3637 (P : Nat → Prop) : Prop := P 357 → P 321 → P 12 → False
def C3640 (P : Nat → Prop) : Prop := P 357 → ¬ P 16 → ¬ P 11 → False
def C3642 (P : Nat → Prop) : Prop := P 349 → ¬ P 7 → P 269 → False
def C3659 (P : Nat → Prop) : Prop := P 323 → P 258 → False
def C3660 (P : Nat → Prop) : Prop := P 321 → P 257 → P 12 → False
def C3662 (P : Nat → Prop) : Prop := P 319 → P 258 → False
def C3665 (P : Nat → Prop) : Prop := P 313 → P 289 → P 30 → False
def C3666 (P : Nat → Prop) : Prop := P 313 → P 229 → P 23 → False
def C3668 (P : Nat → Prop) : Prop := P 303 → P 118 → P 9 → False
def C3669 (P : Nat → Prop) : Prop := P 299 → P 118 → P 9 → False
def C3679 (P : Nat → Prop) : Prop := P 106 → P 74 → P 258 → False
def C3698 (P : Nat → Prop) : Prop := P 188 → P 237 → P 48 → False
def C3703 (P : Nat → Prop) : Prop := P 237 → ¬ P 22 → ¬ P 27 → False
def C3717 (P : Nat → Prop) : Prop := P 187 → P 103 → ¬ P 4 → False
def C3718 (P : Nat → Prop) : Prop := P 186 → P 66 → ¬ P 16 → False
def C3720 (P : Nat → Prop) : Prop := P 182 → P 66 → ¬ P 8 → False
def C3739 (P : Nat → Prop) : Prop := P 82 → P 70 → ¬ P 6 → False
def C3740 (P : Nat → Prop) : Prop := P 345 → P 269 → P 16 → ¬ P 5 → False
def C3757 (P : Nat → Prop) : Prop := P 246 → ¬ P 66 → ¬ P 58 → ¬ P 27 → False
def C3758 (P : Nat → Prop) : Prop := ¬ P 46 → ¬ P 38 → ¬ P 58 → ¬ P 78 → ¬ P 27 → False
def C3760 (P : Nat → Prop) : Prop := ¬ P 93 → P 70 → ¬ P 16 → ¬ P 82 → ¬ P 79 → ¬ P 83 → ¬ P 87 → ¬ P 78 → ¬ P 89 → ¬ P 85 → ¬ P 81 → ¬ P 77 → ¬ P 84 → ¬ P 91 → ¬ P 76 → ¬ P 80 → ¬ P 88 → ¬ P 92 → ¬ P 12 → ¬ P 75 → False
def C3761 (P : Nat → Prop) : Prop := P 38 → ¬ P 58 → ¬ P 258 → ¬ P 31 → False
def C3767 (P : Nat → Prop) : Prop := P 257 → ¬ P 244 → ¬ P 248 → ¬ P 247 → ¬ P 251 → ¬ P 242 → ¬ P 243 → ¬ P 246 → ¬ P 11 → ¬ P 250 → ¬ P 252 → ¬ P 13 → False
def C3769 (P : Nat → Prop) : Prop := ¬ P 409 → ¬ P 413 → ¬ P 23 → ¬ P 414 → P 24 → False
def C3770 (P : Nat → Prop) : Prop := ¬ P 13 → ¬ P 10 → P 58 → False
def C3771 (P : Nat → Prop) : Prop := P 8 → P 269 → P 321 → P 10 → False
def C3772 (P : Nat → Prop) : Prop := P 44 → P 321 → P 10 → False
def C3773 (P : Nat → Prop) : Prop := P 72 → ¬ P 111 → ¬ P 191 → ¬ P 184 → P 269 → P 321 → P 10 → False
def C3774 (P : Nat → Prop) : Prop := P 183 → ¬ P 72 → ¬ P 111 → ¬ P 91 → ¬ P 84 → P 269 → P 321 → P 10 → False
def C3775 (P : Nat → Prop) : Prop := P 187 → ¬ P 72 → ¬ P 111 → ¬ P 91 → ¬ P 84 → P 269 → P 321 → P 10 → False
def C3776 (P : Nat → Prop) : Prop := P 188 → P 269 → P 321 → P 10 → False
def C3777 (P : Nat → Prop) : Prop := P 91 → P 269 → P 313 → P 31 → False
def C3778 (P : Nat → Prop) : Prop := P 84 → ¬ P 433 → ¬ P 417 → P 10 → False
def C3779 (P : Nat → Prop) : Prop := P 361 → ¬ P 433 → ¬ P 425 → ¬ P 417 → P 26 → False
def C3780 (P : Nat → Prop) : Prop := P 111 → P 365 → P 313 → False
def C3781 (P : Nat → Prop) : Prop := ¬ P 191 → ¬ P 184 → P 269 → P 321 → P 10 → False
def C3782 (P : Nat → Prop) : Prop := P 191 → P 269 → P 321 → P 10 → False
def C3783 (P : Nat → Prop) : Prop := P 269 → P 321 → P 10 → False
def C3784 (P : Nat → Prop) : Prop := P 353 → P 237 → P 321 → P 10 → False
def C3785 (P : Nat → Prop) : Prop := P 237 → P 321 → P 10 → False
def C3786 (P : Nat → Prop) : Prop := ¬ P 7 → P 321 → P 10 → False
def C3787 (P : Nat → Prop) : Prop := P 321 → P 10 → False
def C3788 (P : Nat → Prop) : Prop := ¬ P 433 → ¬ P 425 → ¬ P 357 → ¬ P 393 → ¬ P 373 → P 10 → False
def C3789 (P : Nat → Prop) : Prop := P 433 → ¬ P 353 → P 20 → False
def C3790 (P : Nat → Prop) : Prop := P 425 → ¬ P 393 → P 21 → False
def C3791 (P : Nat → Prop) : Prop := P 8 → P 273 → P 10 → False
def C3792 (P : Nat → Prop) : Prop := ¬ P 433 → ¬ P 429 → P 10 → False
def C3793 (P : Nat → Prop) : Prop := P 433 → P 273 → P 10 → False
def C3794 (P : Nat → Prop) : Prop := P 273 → P 10 → False
def C3795 (P : Nat → Prop) : Prop := ¬ P 6 → ¬ P 433 → P 10 → False
def C3796 (P : Nat → Prop) : Prop := ¬ P 433 → P 10 → False
def C3797 (P : Nat → Prop) : Prop := P 10 → False
def C3798 (P : Nat → Prop) : Prop := P 4 → False
def C3799 (P : Nat → Prop) : Prop := P 52 → False
def C3800 (P : Nat → Prop) : Prop := P 48 → False
def C3801 (P : Nat → Prop) : Prop := P 1 → False
def C3802 (P : Nat → Prop) : Prop := P 40 → False
def C3803 (P : Nat → Prop) : Prop := P 36 → False
def C3804 (P : Nat → Prop) : Prop := P 0 → False
def C3805 (P : Nat → Prop) : Prop := P 51 → False
def C3806 (P : Nat → Prop) : Prop := P 44 → False
def C3807 (P : Nat → Prop) : Prop := P 47 → False
def C3808 (P : Nat → Prop) : Prop := P 43 → False
def C3809 (P : Nat → Prop) : Prop := P 39 → False
def C3810 (P : Nat → Prop) : Prop := P 35 → False
def C3811 (P : Nat → Prop) : Prop := P 274 → ¬ P 241 → P 30 → ¬ P 237 → False
def C3813 (P : Nat → Prop) : Prop := ¬ P 11 → P 12 → P 273 → False
def C3814 (P : Nat → Prop) : Prop := P 11 → P 273 → ¬ P 241 → P 30 → ¬ P 237 → False
def C3816 (P : Nat → Prop) : Prop := P 13 → ¬ P 22 → ¬ P 12 → ¬ P 11 → P 23 → ¬ P 20 → ¬ P 6 → ¬ P 3 → P 8 → P 26 → False
def C3822 (P : Nat → Prop) : Prop := P 241 → P 30 → False
def C3824 (P : Nat → Prop) : Prop := P 12 → ¬ P 261 → ¬ P 11 → ¬ P 274 → P 31 → ¬ P 257 → False
def C3828 (P : Nat → Prop) : Prop := ¬ P 22 → ¬ P 13 → P 14 → P 17 → ¬ P 8 → ¬ P 12 → ¬ P 11 → ¬ P 413 → ¬ P 409 → P 26 → ¬ P 157 → False
def C3831 (P : Nat → Prop) : Prop := P 24 → ¬ P 97 → ¬ P 414 → ¬ P 22 → ¬ P 14 → ¬ P 8 → ¬ P 2 → ¬ P 413 → ¬ P 409 → P 27 → False
def C3834 (P : Nat → Prop) : Prop := ¬ P 24 → ¬ P 23 → ¬ P 2 → P 31 → ¬ P 5 → ¬ P 7 → ¬ P 11 → ¬ P 12 → P 16 → ¬ P 14 → ¬ P 8 → ¬ P 3 → P 17 → P 26 → ¬ P 6 → ¬ P 21 → ¬ P 20 → ¬ P 22 → P 27 → P 30 → False
def C3835 (P : Nat → Prop) : Prop := ¬ P 24 → P 16 → P 17 → P 26 → ¬ P 22 → ¬ P 8 → False
def C3837 (P : Nat → Prop) : Prop := P 24 → ¬ P 9 → ¬ P 22 → ¬ P 3 → False
def C3841 (P : Nat → Prop) : Prop := ¬ P 78 → ¬ P 82 → ¬ P 66 → ¬ P 27 → ¬ P 58 → ¬ P 16 → ¬ P 71 → ¬ P 64 → ¬ P 73 → ¬ P 57 → ¬ P 93 → ¬ P 89 → ¬ P 85 → ¬ P 81 → ¬ P 77 → ¬ P 12 → ¬ P 6 → False
def C3846 (P : Nat → Prop) : Prop := ¬ P 12 → ¬ P 6 → ¬ P 82 → ¬ P 78 → P 22 → P 9 → False
def C3847 (P : Nat → Prop) : Prop := P 12 → ¬ P 274 → P 14 → P 31 → False
def C3848 (P : Nat → Prop) : Prop := ¬ P 12 → P 22 → P 9 → False
def C3849 (P : Nat → Prop) : Prop := P 274 → P 30 → False
def C3850 (P : Nat → Prop) : Prop := P 8 → P 31 → False
def C3851 (P : Nat → Prop) : Prop := ¬ P 22 → ¬ P 13 → P 14 → ¬ P 12 → ¬ P 8 → False
def C3852 (P : Nat → Prop) : Prop := ¬ P 13 → P 14 → ¬ P 12 → ¬ P 8 → False
def C3853 (P : Nat → Prop) : Prop := ¬ P 21 → ¬ P 372 → ¬ P 363 → ¬ P 371 → P 22 → P 26 → ¬ P 367 → P 24 → False
def C3854 (P : Nat → Prop) : Prop := ¬ P 20 → ¬ P 73 → ¬ P 74 → ¬ P 70 → ¬ P 66 → ¬ P 81 → ¬ P 82 → ¬ P 85 → ¬ P 86 → ¬ P 93 → ¬ P 94 → ¬ P 89 → ¬ P 90 → ¬ P 9 → P 23 → P 24 → ¬ P 12 → ¬ P 6 → False
def C3855 (P : Nat → Prop) : Prop := P 78 → ¬ P 41 → ¬ P 45 → ¬ P 46 → ¬ P 49 → ¬ P 50 → ¬ P 53 → ¬ P 54 → ¬ P 73 → ¬ P 74 → ¬ P 70 → ¬ P 66 → ¬ P 9 → ¬ P 42 → ¬ P 11 → ¬ P 8 → False
def C3856 (P : Nat → Prop) : Prop := P 22 → P 14 → ¬ P 12 → P 27 → False
def C3857 (P : Nat → Prop) : Prop := P 14 → ¬ P 12 → P 27 → False
def C3858 (P : Nat → Prop) : Prop := P 24 → P 9 → ¬ P 22 → ¬ P 14 → P 27 → False
def C3859 (P : Nat → Prop) : Prop := ¬ P 16 → ¬ P 157 → ¬ P 161 → ¬ P 162 → ¬ P 165 → ¬ P 166 → ¬ P 169 → ¬ P 170 → ¬ P 173 → ¬ P 174 → P 30 → ¬ P 13 → ¬ P 11 → ¬ P 8 → False
def C3860 (P : Nat → Prop) : Prop := ¬ P 22 → ¬ P 12 → P 27 → False
def C3861 (P : Nat → Prop) : Prop := ¬ P 21 → P 22 → P 27 → False
def C3862 (P : Nat → Prop) : Prop := ¬ P 12 → P 27 → False
def C3863 (P : Nat → Prop) : Prop := P 27 → False
def C3864 (P : Nat → Prop) : Prop := P 17 → False
def C3865 (P : Nat → Prop) : Prop := P 24 → False
def C3866 (P : Nat → Prop) : Prop := P 26 → False
def C3873 (P : Nat → Prop) : Prop := P 14 → False
def C3874 (P : Nat → Prop) : Prop := P 16 → False
def C3875 (P : Nat → Prop) : Prop := P 326 → False
def C3876 (P : Nat → Prop) : Prop := P 325 → False
def C3877 (P : Nat → Prop) : Prop := P 322 → False
def C3878 (P : Nat → Prop) : Prop := P 321 → False
def C3879 (P : Nat → Prop) : Prop := P 58 → False
def C3880 (P : Nat → Prop) : Prop := P 333 → False
def C3881 (P : Nat → Prop) : Prop := P 332 → False
def C3882 (P : Nat → Prop) : Prop := P 334 → False
def C3883 (P : Nat → Prop) : Prop := P 272 → False
def C3884 (P : Nat → Prop) : Prop := P 268 → False
def C3887 (P : Nat → Prop) : Prop := P 267 → False
def C3888 (P : Nat → Prop) : Prop := P 263 → False
def C3889 (P : Nat → Prop) : Prop := P 22 → False
def C3890 (P : Nat → Prop) : Prop := P 23 → False
def C3899 (P : Nat → Prop) : Prop := P 8 → False
def C3900 (P : Nat → Prop) : Prop := P 12 → False
def C3901 (P : Nat → Prop) : Prop := P 13 → False
def C3902 (P : Nat → Prop) : Prop := P 306 → False
def C3903 (P : Nat → Prop) : Prop := P 305 → False
def C3904 (P : Nat → Prop) : Prop := P 302 → False
def C3905 (P : Nat → Prop) : Prop := P 301 → False
def C3906 (P : Nat → Prop) : Prop := P 312 → False
def C3907 (P : Nat → Prop) : Prop := P 132 → False
def C3908 (P : Nat → Prop) : Prop := P 128 → False
def C3909 (P : Nat → Prop) : Prop := P 260 → False
def C3910 (P : Nat → Prop) : Prop := P 256 → False
def C3911 (P : Nat → Prop) : Prop := P 127 → False
def C3912 (P : Nat → Prop) : Prop := P 123 → False
def C3913 (P : Nat → Prop) : Prop := P 259 → False
def C3914 (P : Nat → Prop) : Prop := P 255 → False
def C3915 (P : Nat → Prop) : Prop := P 330 → False
def C3916 (P : Nat → Prop) : Prop := P 329 → False
def C3917 (P : Nat → Prop) : Prop := P 328 → False
def C3918 (P : Nat → Prop) : Prop := P 318 → False
def C3919 (P : Nat → Prop) : Prop := P 317 → False
def C3920 (P : Nat → Prop) : Prop := P 252 → False
def C3921 (P : Nat → Prop) : Prop := P 248 → False
def C3924 (P : Nat → Prop) : Prop := P 247 → False
def C3925 (P : Nat → Prop) : Prop := P 243 → False
def C3926 (P : Nat → Prop) : Prop := P 21 → False
def C3930 (P : Nat → Prop) : Prop := P 237 → False
def C3938 (P : Nat → Prop) : Prop := P 6 → False
def C3939 (P : Nat → Prop) : Prop := P 7 → False
def C3949 (P : Nat → Prop) : Prop := P 119 → False
def C3950 (P : Nat → Prop) : Prop := P 115 → False
def C3953 (P : Nat → Prop) : Prop := P 181 → False
def C3954 (P : Nat → Prop) : Prop := P 185 → False
def C3955 (P : Nat → Prop) : Prop := P 189 → False
def C3956 (P : Nat → Prop) : Prop := P 193 → False
def C3957 (P : Nat → Prop) : Prop := P 177 → False
def C3960 (P : Nat → Prop) : Prop := P 11 → False
def C3969 (P : Nat → Prop) : Prop := P 271 → False
def C3970 (P : Nat → Prop) : Prop := P 264 → False
def C3971 (P : Nat → Prop) : Prop := P 310 → False
def C3972 (P : Nat → Prop) : Prop := P 309 → False
def C3973 (P : Nat → Prop) : Prop := P 308 → False
def C3974 (P : Nat → Prop) : Prop := P 298 → False
def C3975 (P : Nat → Prop) : Prop := P 297 → False
def C3976 (P : Nat → Prop) : Prop := P 112 → False
def C3977 (P : Nat → Prop) : Prop := P 108 → False
def C3980 (P : Nat → Prop) : Prop := P 107 → False
def C3981 (P : Nat → Prop) : Prop := P 103 → False
def C3982 (P : Nat → Prop) : Prop := P 239 → False
def C3983 (P : Nat → Prop) : Prop := P 235 → False
def C3984 (P : Nat → Prop) : Prop := P 20 → False
def C3991 (P : Nat → Prop) : Prop := P 3 → False
def C3992 (P : Nat → Prop) : Prop := P 5 → False
def C4006 (P : Nat → Prop) : Prop := P 77 → False
def C4007 (P : Nat → Prop) : Prop := P 81 → False
def C4008 (P : Nat → Prop) : Prop := P 85 → False
def C4009 (P : Nat → Prop) : Prop := P 89 → False
def C4010 (P : Nat → Prop) : Prop := P 93 → False
def C4015 (P : Nat → Prop) : Prop := P 99 → False
def C4016 (P : Nat → Prop) : Prop := P 95 → False
def C4026 (P : Nat → Prop) : Prop := P 72 → False
def C4027 (P : Nat → Prop) : Prop := P 68 → False
def C4028 (P : Nat → Prop) : Prop := P 67 → False
def C4029 (P : Nat → Prop) : Prop := P 63 → False
def C4030 (P : Nat → Prop) : Prop := P 251 → False
def C4031 (P : Nat → Prop) : Prop := P 244 → False
def C4032 (P : Nat → Prop) : Prop := P 357 → False
def C4034 (P : Nat → Prop) : Prop := P 41 → False
def C4035 (P : Nat → Prop) : Prop := P 45 → False
def C4036 (P : Nat → Prop) : Prop := P 49 → False
def C4037 (P : Nat → Prop) : Prop := P 53 → False
def C4038 (P : Nat → Prop) : Prop := P 37 → False
def C4047 (P : Nat → Prop) : Prop := P 2 → False
def C4055 (P : Nat → Prop) : Prop := P 120 → False
def C4056 (P : Nat → Prop) : Prop := P 116 → False
def C4057 (P : Nat → Prop) : Prop := P 131 → False
def C4058 (P : Nat → Prop) : Prop := P 124 → False
def C4059 (P : Nat → Prop) : Prop := P 117 → False
def C4060 (P : Nat → Prop) : Prop := P 121 → False
def C4061 (P : Nat → Prop) : Prop := P 125 → False
def C4062 (P : Nat → Prop) : Prop := P 129 → False
def C4063 (P : Nat → Prop) : Prop := P 133 → False
def C4068 (P : Nat → Prop) : Prop := P 60 → False
def C4069 (P : Nat → Prop) : Prop := P 56 → False
def C4070 (P : Nat → Prop) : Prop := P 59 → False
def C4071 (P : Nat → Prop) : Prop := P 55 → False
def C4072 (P : Nat → Prop) : Prop := P 161 → False
def C4073 (P : Nat → Prop) : Prop := P 165 → False
def C4074 (P : Nat → Prop) : Prop := P 169 → False
def C4075 (P : Nat → Prop) : Prop := P 173 → False
def C4076 (P : Nat → Prop) : Prop := P 157 → False
def C4079 (P : Nat → Prop) : Prop := P 100 → False
def C4080 (P : Nat → Prop) : Prop := P 96 → False
def C4081 (P : Nat → Prop) : Prop := P 101 → False
def C4082 (P : Nat → Prop) : Prop := P 105 → False
def C4083 (P : Nat → Prop) : Prop := P 109 → False
def C4084 (P : Nat → Prop) : Prop := P 113 → False
def C4085 (P : Nat → Prop) : Prop := P 104 → False
def C4086 (P : Nat → Prop) : Prop := P 111 → False
def C4087 (P : Nat → Prop) : Prop := P 97 → False
def C4088 (P : Nat → Prop) : Prop := P 57 → False
def C4089 (P : Nat → Prop) : Prop := P 73 → False
def C4090 (P : Nat → Prop) : Prop := P 64 → False
def C4091 (P : Nat → Prop) : Prop := P 71 → False
def C4092 (P : Nat → Prop) : Prop := P 61 → False
def C4093 (P : Nat → Prop) : Prop := P 65 → False
def C4094 (P : Nat → Prop) : Prop := P 69 → False
def C4095 (P : Nat → Prop) : Prop := P 38 → ¬ P 66 → ¬ P 9 → False
def C4096 (P : Nat → Prop) : Prop := P 82 → P 46 → P 74 → ¬ P 246 → ¬ P 9 → False
def C4097 (P : Nat → Prop) : Prop := P 46 → P 74 → ¬ P 246 → ¬ P 9 → False
def C4098 (P : Nat → Prop) : Prop := ¬ P 46 → ¬ P 50 → ¬ P 54 → ¬ P 38 → False
def C4099 (P : Nat → Prop) : Prop := P 74 → ¬ P 66 → ¬ P 9 → False
def C4100 (P : Nat → Prop) : Prop := ¬ P 66 → ¬ P 9 → False
def C4101 (P : Nat → Prop) : Prop := ¬ P 9 → False
def C4116 (P : Nat → Prop) : Prop := P 365 → False
def C4118 (P : Nat → Prop) : Prop := P 361 → False
def C4119 (P : Nat → Prop) : Prop := P 66 → False
def C4120 (P : Nat → Prop) : Prop := P 246 → False
def C4121 (P : Nat → Prop) : Prop := P 242 → P 38 → False
def C4122 (P : Nat → Prop) : Prop := P 134 → ¬ P 186 → P 258 → ¬ P 182 → False
def C4123 (P : Nat → Prop) : Prop := P 250 → P 38 → False
def C4124 (P : Nat → Prop) : Prop := P 38 → False
def C4125 (P : Nat → Prop) : Prop := ¬ P 46 → False
def C4126 (P : Nat → Prop) : Prop := P 194 → False
def C4127 (P : Nat → Prop) : Prop := P 174 → False
def C4128 (P : Nat → Prop) : Prop := P 274 → False
def C4129 (P : Nat → Prop) : Prop := P 254 → False
def C4133 (P : Nat → Prop) : Prop := P 70 → False
def C4134 (P : Nat → Prop) : Prop := ¬ P 74 → False
def C4137 (P : Nat → Prop) : Prop := P 130 → False
def C4138 (P : Nat → Prop) : Prop := P 114 → False
def C4139 (P : Nat → Prop) : Prop := P 110 → False
def C4141 (P : Nat → Prop) : Prop := ¬ P 258 → ¬ P 31 → False
def C4142 (P : Nat → Prop) : Prop := ¬ P 31 → False
def C4148 (P : Nat → Prop) : Prop := ¬ P 257 → False
def C4161 (P : Nat → Prop) : Prop := ¬ P 30 → False
def C4162 (P : Nat → Prop) : Prop := P 238 → False
def C4176 (P : Nat → Prop) : Prop := P 242 → False
def C4179 (P : Nat → Prop) : Prop := P 250 → False
def C4188 (P : Nat → Prop) : Prop := False

structure B0 (P : Nat → Prop) : Prop where
  c1 : C1 P
  c2 : C2 P
  c3 : C3 P
  c4 : C4 P
  c5 : C5 P
  c6 : C6 P
  c7 : C7 P
  c8 : C8 P
  c9 : C9 P
  c10 : C10 P
  c11 : C11 P
  c12 : C12 P
  c13 : C13 P
  c14 : C14 P
  c15 : C15 P
  c16 : C16 P
  c17 : C17 P
  c18 : C18 P
  c19 : C19 P
  c20 : C20 P
  c21 : C21 P
  c22 : C22 P
  c23 : C23 P
  c24 : C24 P
  c25 : C25 P
  c26 : C26 P
  c27 : C27 P
  c28 : C28 P
  c29 : C29 P
  c30 : C30 P
  c31 : C31 P
  c32 : C32 P
  c33 : C33 P
  c34 : C34 P
  c35 : C35 P
  c36 : C36 P
  c37 : C37 P
  c38 : C38 P
  c39 : C39 P
  c40 : C40 P
  c41 : C41 P
  c42 : C42 P
  c43 : C43 P
  c44 : C44 P
  c45 : C45 P

structure B1 (P : Nat → Prop) : Prop where
  c46 : C46 P
  c47 : C47 P
  c48 : C48 P
  c49 : C49 P
  c50 : C50 P
  c51 : C51 P
  c52 : C52 P
  c53 : C53 P
  c54 : C54 P
  c55 : C55 P
  c56 : C56 P
  c57 : C57 P
  c58 : C58 P
  c59 : C59 P
  c60 : C60 P
  c61 : C61 P
  c64 : C64 P
  c66 : C66 P
  c67 : C67 P
  c70 : C70 P
  c72 : C72 P
  c73 : C73 P
  c76 : C76 P
  c78 : C78 P
  c79 : C79 P
  c82 : C82 P
  c84 : C84 P
  c85 : C85 P
  c90 : C90 P

structure B2 (P : Nat → Prop) : Prop where
  c91 : C91 P
  c92 : C92 P
  c95 : C95 P
  c97 : C97 P
  c98 : C98 P
  c101 : C101 P
  c103 : C103 P
  c104 : C104 P
  c107 : C107 P
  c108 : C108 P
  c109 : C109 P
  c110 : C110 P
  c113 : C113 P
  c115 : C115 P
  c116 : C116 P
  c118 : C118 P
  c121 : C121 P
  c122 : C122 P
  c123 : C123 P
  c126 : C126 P
  c128 : C128 P
  c129 : C129 P
  c132 : C132 P
  c134 : C134 P
  c135 : C135 P

structure B3 (P : Nat → Prop) : Prop where
  c138 : C138 P
  c140 : C140 P
  c141 : C141 P
  c144 : C144 P
  c146 : C146 P
  c147 : C147 P
  c152 : C152 P
  c153 : C153 P
  c154 : C154 P
  c155 : C155 P
  c156 : C156 P
  c157 : C157 P
  c159 : C159 P
  c160 : C160 P
  c161 : C161 P
  c162 : C162 P
  c163 : C163 P
  c165 : C165 P
  c166 : C166 P
  c167 : C167 P
  c169 : C169 P
  c170 : C170 P
  c171 : C171 P
  c172 : C172 P
  c173 : C173 P
  c175 : C175 P
  c177 : C177 P
  c178 : C178 P
  c179 : C179 P
  c180 : C180 P

structure B4 (P : Nat → Prop) : Prop where
  c181 : C181 P
  c183 : C183 P
  c184 : C184 P
  c185 : C185 P
  c188 : C188 P
  c190 : C190 P
  c191 : C191 P
  c194 : C194 P
  c196 : C196 P
  c197 : C197 P
  c200 : C200 P
  c202 : C202 P
  c203 : C203 P
  c206 : C206 P
  c208 : C208 P
  c209 : C209 P
  c214 : C214 P
  c215 : C215 P
  c216 : C216 P
  c217 : C217 P
  c218 : C218 P
  c219 : C219 P
  c221 : C221 P
  c222 : C222 P
  c223 : C223 P
  c224 : C224 P
  c225 : C225 P

structure B5 (P : Nat → Prop) : Prop where
  c227 : C227 P
  c228 : C228 P
  c229 : C229 P
  c231 : C231 P
  c233 : C233 P
  c234 : C234 P
  c237 : C237 P
  c239 : C239 P
  c240 : C240 P
  c243 : C243 P
  c245 : C245 P
  c246 : C246 P
  c247 : C247 P
  c250 : C250 P
  c252 : C252 P
  c253 : C253 P
  c256 : C256 P
  c258 : C258 P
  c259 : C259 P
  c262 : C262 P
  c264 : C264 P
  c265 : C265 P
  c268 : C268 P
  c270 : C270 P

structure B6 (P : Nat → Prop) : Prop where
  c271 : C271 P
  c274 : C274 P
  c276 : C276 P
  c277 : C277 P
  c278 : C278 P
  c281 : C281 P
  c283 : C283 P
  c284 : C284 P
  c287 : C287 P
  c289 : C289 P
  c290 : C290 P
  c293 : C293 P
  c295 : C295 P
  c296 : C296 P
  c297 : C297 P
  c299 : C299 P
  c301 : C301 P
  c302 : C302 P
  c305 : C305 P
  c307 : C307 P
  c308 : C308 P
  c309 : C309 P
  c310 : C310 P
  c312 : C312 P
  c314 : C314 P
  c315 : C315 P

structure B7 (P : Nat → Prop) : Prop where
  c316 : C316 P
  c318 : C318 P
  c320 : C320 P
  c321 : C321 P
  c324 : C324 P
  c326 : C326 P
  c327 : C327 P
  c330 : C330 P
  c332 : C332 P
  c333 : C333 P
  c338 : C338 P
  c339 : C339 P
  c340 : C340 P
  c343 : C343 P
  c346 : C346 P
  c349 : C349 P
  c352 : C352 P
  c355 : C355 P
  c358 : C358 P

structure B8 (P : Nat → Prop) : Prop where
  c361 : C361 P
  c364 : C364 P
  c370 : C370 P
  c371 : C371 P
  c374 : C374 P
  c376 : C376 P
  c377 : C377 P
  c380 : C380 P
  c382 : C382 P
  c383 : C383 P
  c386 : C386 P
  c388 : C388 P
  c389 : C389 P
  c392 : C392 P
  c394 : C394 P
  c395 : C395 P
  c400 : C400 P
  c401 : C401 P
  c402 : C402 P
  c405 : C405 P

structure B9 (P : Nat → Prop) : Prop where
  c407 : C407 P
  c408 : C408 P
  c411 : C411 P
  c413 : C413 P
  c414 : C414 P
  c417 : C417 P
  c419 : C419 P
  c420 : C420 P
  c423 : C423 P
  c425 : C425 P
  c426 : C426 P
  c431 : C431 P
  c432 : C432 P
  c433 : C433 P
  c434 : C434 P
  c436 : C436 P
  c438 : C438 P
  c439 : C439 P
  c440 : C440 P
  c442 : C442 P
  c444 : C444 P
  c445 : C445 P
  c448 : C448 P
  c450 : C450 P

structure B10 (P : Nat → Prop) : Prop where
  c451 : C451 P
  c454 : C454 P
  c456 : C456 P
  c457 : C457 P
  c462 : C462 P
  c463 : C463 P
  c464 : C464 P
  c465 : C465 P
  c467 : C467 P
  c469 : C469 P
  c470 : C470 P
  c471 : C471 P
  c473 : C473 P
  c475 : C475 P
  c476 : C476 P
  c479 : C479 P
  c481 : C481 P
  c482 : C482 P
  c485 : C485 P
  c487 : C487 P
  c488 : C488 P
  c493 : C493 P
  c494 : C494 P
  c495 : C495 P

structure B11 (P : Nat → Prop) : Prop where
  c496 : C496 P
  c498 : C498 P
  c501 : C501 P
  c502 : C502 P
  c504 : C504 P
  c507 : C507 P
  c508 : C508 P
  c510 : C510 P
  c513 : C513 P
  c516 : C516 P
  c519 : C519 P
  c525 : C525 P
  c526 : C526 P
  c529 : C529 P
  c531 : C531 P
  c532 : C532 P
  c535 : C535 P
  c537 : C537 P
  c538 : C538 P

structure B12 (P : Nat → Prop) : Prop where
  c541 : C541 P
  c543 : C543 P
  c544 : C544 P
  c547 : C547 P
  c549 : C549 P
  c550 : C550 P
  c555 : C555 P
  c556 : C556 P
  c557 : C557 P
  c560 : C560 P
  c562 : C562 P
  c563 : C563 P
  c566 : C566 P
  c568 : C568 P
  c569 : C569 P
  c572 : C572 P
  c574 : C574 P
  c575 : C575 P
  c578 : C578 P
  c580 : C580 P
  c581 : C581 P
  c583 : C583 P
  c584 : C584 P

structure B13 (P : Nat → Prop) : Prop where
  c586 : C586 P
  c587 : C587 P
  c588 : C588 P
  c589 : C589 P
  c591 : C591 P
  c593 : C593 P
  c594 : C594 P
  c595 : C595 P
  c597 : C597 P
  c599 : C599 P
  c600 : C600 P
  c603 : C603 P
  c605 : C605 P
  c606 : C606 P
  c609 : C609 P
  c611 : C611 P
  c612 : C612 P
  c614 : C614 P
  c617 : C617 P
  c618 : C618 P
  c619 : C619 P
  c620 : C620 P
  c622 : C622 P
  c625 : C625 P
  c626 : C626 P
  c628 : C628 P

structure B14 (P : Nat → Prop) : Prop where
  c631 : C631 P
  c634 : C634 P
  c637 : C637 P
  c640 : C640 P
  c643 : C643 P
  c649 : C649 P
  c650 : C650 P
  c651 : C651 P
  c653 : C653 P
  c656 : C656 P
  c657 : C657 P
  c659 : C659 P
  c662 : C662 P
  c663 : C663 P
  c665 : C665 P
  c668 : C668 P
  c671 : C671 P
  c674 : C674 P
  c675 : C675 P

structure B15 (P : Nat → Prop) : Prop where
  c680 : C680 P
  c712 : C712 P
  c713 : C713 P
  c714 : C714 P
  c715 : C715 P
  c716 : C716 P
  c717 : C717 P
  c718 : C718 P
  c719 : C719 P
  c720 : C720 P

structure B16 (P : Nat → Prop) : Prop where
  c721 : C721 P
  c723 : C723 P
  c724 : C724 P
  c725 : C725 P
  c726 : C726 P
  c727 : C727 P
  c728 : C728 P
  c729 : C729 P
  c730 : C730 P
  c731 : C731 P
  c732 : C732 P
  c733 : C733 P
  c736 : C736 P
  c739 : C739 P
  c744 : C744 P
  c745 : C745 P
  c747 : C747 P
  c748 : C748 P
  c750 : C750 P
  c751 : C751 P
  c755 : C755 P
  c756 : C756 P
  c757 : C757 P
  c758 : C758 P
  c759 : C759 P
  c760 : C760 P
  c761 : C761 P
  c762 : C762 P
  c763 : C763 P
  c764 : C764 P
  c765 : C765 P

structure B17 (P : Nat → Prop) : Prop where
  c766 : C766 P
  c767 : C767 P
  c768 : C768 P
  c769 : C769 P
  c770 : C770 P
  c771 : C771 P
  c772 : C772 P
  c773 : C773 P
  c774 : C774 P
  c775 : C775 P
  c776 : C776 P
  c779 : C779 P
  c780 : C780 P
  c783 : C783 P
  c784 : C784 P
  c785 : C785 P
  c792 : C792 P
  c800 : C800 P
  c802 : C802 P
  c803 : C803 P
  c804 : C804 P
  c806 : C806 P
  c807 : C807 P
  c809 : C809 P

structure B18 (P : Nat → Prop) : Prop where
  c811 : C811 P
  c812 : C812 P
  c817 : C817 P
  c821 : C821 P
  c822 : C822 P
  c823 : C823 P
  c825 : C825 P
  c826 : C826 P
  c827 : C827 P
  c828 : C828 P
  c829 : C829 P
  c830 : C830 P
  c831 : C831 P
  c832 : C832 P
  c834 : C834 P
  c837 : C837 P
  c838 : C838 P

structure B19 (P : Nat → Prop) : Prop where
  c860 : C860 P
  c861 : C861 P
  c862 : C862 P
  c863 : C863 P
  c866 : C866 P
  c867 : C867 P
  c868 : C868 P
  c870 : C870 P
  c872 : C872 P
  c873 : C873 P
  c874 : C874 P
  c875 : C875 P
  c877 : C877 P
  c878 : C878 P
  c879 : C879 P
  c881 : C881 P
  c882 : C882 P
  c883 : C883 P
  c885 : C885 P
  c886 : C886 P
  c887 : C887 P
  c888 : C888 P
  c889 : C889 P
  c890 : C890 P
  c891 : C891 P
  c893 : C893 P
  c895 : C895 P
  c897 : C897 P
  c899 : C899 P
  c900 : C900 P

structure B20 (P : Nat → Prop) : Prop where
  c901 : C901 P
  c903 : C903 P
  c904 : C904 P
  c905 : C905 P
  c906 : C906 P
  c907 : C907 P
  c908 : C908 P
  c909 : C909 P
  c910 : C910 P
  c911 : C911 P
  c912 : C912 P
  c916 : C916 P
  c917 : C917 P
  c919 : C919 P
  c920 : C920 P
  c921 : C921 P
  c922 : C922 P
  c924 : C924 P
  c925 : C925 P
  c926 : C926 P
  c927 : C927 P
  c929 : C929 P
  c930 : C930 P
  c931 : C931 P
  c933 : C933 P
  c935 : C935 P
  c936 : C936 P
  c937 : C937 P
  c938 : C938 P
  c939 : C939 P
  c940 : C940 P
  c941 : C941 P
  c942 : C942 P
  c943 : C943 P
  c944 : C944 P
  c945 : C945 P

structure B21 (P : Nat → Prop) : Prop where
  c946 : C946 P
  c947 : C947 P
  c948 : C948 P
  c952 : C952 P
  c953 : C953 P
  c954 : C954 P
  c955 : C955 P
  c956 : C956 P
  c958 : C958 P
  c959 : C959 P
  c960 : C960 P
  c961 : C961 P
  c962 : C962 P
  c963 : C963 P
  c965 : C965 P
  c966 : C966 P
  c967 : C967 P
  c968 : C968 P
  c971 : C971 P
  c975 : C975 P
  c976 : C976 P
  c977 : C977 P
  c982 : C982 P
  c983 : C983 P
  c984 : C984 P
  c985 : C985 P
  c986 : C986 P
  c987 : C987 P
  c988 : C988 P
  c989 : C989 P

structure B22 (P : Nat → Prop) : Prop where
  c995 : C995 P
  c996 : C996 P
  c997 : C997 P
  c998 : C998 P
  c999 : C999 P
  c1000 : C1000 P
  c1001 : C1001 P
  c1002 : C1002 P
  c1003 : C1003 P
  c1004 : C1004 P
  c1005 : C1005 P
  c1006 : C1006 P
  c1007 : C1007 P
  c1008 : C1008 P
  c1009 : C1009 P
  c1010 : C1010 P
  c1011 : C1011 P
  c1014 : C1014 P
  c1015 : C1015 P
  c1017 : C1017 P
  c1019 : C1019 P
  c1020 : C1020 P
  c1022 : C1022 P
  c1023 : C1023 P
  c1024 : C1024 P
  c1025 : C1025 P
  c1026 : C1026 P
  c1027 : C1027 P
  c1028 : C1028 P
  c1029 : C1029 P
  c1032 : C1032 P
  c1033 : C1033 P
  c1034 : C1034 P
  c1035 : C1035 P

structure B23 (P : Nat → Prop) : Prop where
  c1036 : C1036 P
  c1037 : C1037 P
  c1038 : C1038 P
  c1039 : C1039 P
  c1043 : C1043 P
  c1044 : C1044 P
  c1045 : C1045 P
  c1046 : C1046 P
  c1047 : C1047 P
  c1048 : C1048 P
  c1049 : C1049 P
  c1050 : C1050 P
  c1052 : C1052 P
  c1056 : C1056 P
  c1057 : C1057 P
  c1058 : C1058 P
  c1059 : C1059 P
  c1060 : C1060 P
  c1061 : C1061 P
  c1062 : C1062 P
  c1066 : C1066 P
  c1067 : C1067 P
  c1068 : C1068 P
  c1069 : C1069 P
  c1070 : C1070 P
  c1071 : C1071 P
  c1073 : C1073 P
  c1075 : C1075 P
  c1077 : C1077 P
  c1078 : C1078 P

structure B24 (P : Nat → Prop) : Prop where
  c1082 : C1082 P
  c1083 : C1083 P
  c1084 : C1084 P
  c1085 : C1085 P
  c1086 : C1086 P
  c1087 : C1087 P
  c1088 : C1088 P
  c1089 : C1089 P
  c1093 : C1093 P
  c1094 : C1094 P
  c1095 : C1095 P
  c1096 : C1096 P
  c1097 : C1097 P
  c1098 : C1098 P
  c1099 : C1099 P
  c1100 : C1100 P
  c1101 : C1101 P
  c1102 : C1102 P
  c1106 : C1106 P
  c1107 : C1107 P
  c1108 : C1108 P
  c1109 : C1109 P
  c1110 : C1110 P
  c1111 : C1111 P
  c1112 : C1112 P
  c1113 : C1113 P
  c1114 : C1114 P
  c1115 : C1115 P
  c1116 : C1116 P
  c1119 : C1119 P
  c1124 : C1124 P
  c1125 : C1125 P

structure B25 (P : Nat → Prop) : Prop where
  c1126 : C1126 P
  c1127 : C1127 P
  c1128 : C1128 P
  c1129 : C1129 P
  c1130 : C1130 P
  c1132 : C1132 P
  c1136 : C1136 P
  c1137 : C1137 P
  c1138 : C1138 P
  c1139 : C1139 P
  c1140 : C1140 P
  c1142 : C1142 P
  c1144 : C1144 P
  c1145 : C1145 P
  c1147 : C1147 P
  c1149 : C1149 P
  c1150 : C1150 P
  c1151 : C1151 P
  c1152 : C1152 P
  c1156 : C1156 P
  c1157 : C1157 P
  c1158 : C1158 P
  c1159 : C1159 P

structure B26 (P : Nat → Prop) : Prop where
  c1177 : C1177 P
  c1178 : C1178 P
  c1179 : C1179 P
  c1180 : C1180 P
  c1183 : C1183 P
  c1189 : C1189 P
  c1192 : C1192 P
  c1196 : C1196 P
  c1197 : C1197 P
  c1198 : C1198 P
  c1199 : C1199 P
  c1202 : C1202 P
  c1205 : C1205 P
  c1206 : C1206 P
  c1210 : C1210 P
  c1211 : C1211 P
  c1212 : C1212 P

structure B27 (P : Nat → Prop) : Prop where
  c1217 : C1217 P
  c1221 : C1221 P
  c1222 : C1222 P
  c1223 : C1223 P
  c1226 : C1226 P
  c1228 : C1228 P
  c1230 : C1230 P
  c1231 : C1231 P
  c1233 : C1233 P
  c1234 : C1234 P
  c1236 : C1236 P
  c1240 : C1240 P
  c1241 : C1241 P
  c1242 : C1242 P
  c1243 : C1243 P
  c1244 : C1244 P
  c1245 : C1245 P
  c1246 : C1246 P
  c1247 : C1247 P
  c1249 : C1249 P
  c1250 : C1250 P
  c1251 : C1251 P
  c1252 : C1252 P
  c1254 : C1254 P
  c1255 : C1255 P
  c1256 : C1256 P
  c1257 : C1257 P
  c1259 : C1259 P

structure B28 (P : Nat → Prop) : Prop where
  c1261 : C1261 P
  c1262 : C1262 P
  c1263 : C1263 P
  c1264 : C1264 P
  c1265 : C1265 P
  c1266 : C1266 P
  c1267 : C1267 P
  c1268 : C1268 P
  c1270 : C1270 P
  c1271 : C1271 P
  c1273 : C1273 P
  c1274 : C1274 P
  c1275 : C1275 P
  c1277 : C1277 P
  c1278 : C1278 P
  c1279 : C1279 P
  c1280 : C1280 P
  c1282 : C1282 P
  c1284 : C1284 P
  c1285 : C1285 P
  c1286 : C1286 P
  c1287 : C1287 P
  c1288 : C1288 P
  c1289 : C1289 P
  c1290 : C1290 P
  c1292 : C1292 P
  c1293 : C1293 P
  c1294 : C1294 P
  c1295 : C1295 P
  c1296 : C1296 P
  c1297 : C1297 P
  c1298 : C1298 P
  c1299 : C1299 P
  c1300 : C1300 P
  c1301 : C1301 P
  c1302 : C1302 P
  c1303 : C1303 P
  c1304 : C1304 P

structure B29 (P : Nat → Prop) : Prop where
  c1306 : C1306 P
  c1307 : C1307 P
  c1308 : C1308 P
  c1309 : C1309 P
  c1310 : C1310 P
  c1311 : C1311 P
  c1313 : C1313 P
  c1314 : C1314 P
  c1317 : C1317 P
  c1319 : C1319 P
  c1321 : C1321 P
  c1324 : C1324 P
  c1327 : C1327 P
  c1328 : C1328 P
  c1329 : C1329 P
  c1330 : C1330 P
  c1331 : C1331 P
  c1332 : C1332 P
  c1333 : C1333 P
  c1334 : C1334 P
  c1335 : C1335 P
  c1338 : C1338 P
  c1339 : C1339 P
  c1340 : C1340 P
  c1342 : C1342 P
  c1343 : C1343 P
  c1345 : C1345 P
  c1347 : C1347 P
  c1348 : C1348 P
  c1349 : C1349 P
  c1350 : C1350 P

structure B30 (P : Nat → Prop) : Prop where
  c1351 : C1351 P
  c1352 : C1352 P
  c1353 : C1353 P
  c1354 : C1354 P
  c1355 : C1355 P
  c1357 : C1357 P
  c1358 : C1358 P
  c1359 : C1359 P
  c1365 : C1365 P
  c1366 : C1366 P
  c1367 : C1367 P
  c1368 : C1368 P
  c1369 : C1369 P
  c1370 : C1370 P
  c1371 : C1371 P
  c1372 : C1372 P
  c1373 : C1373 P
  c1377 : C1377 P
  c1380 : C1380 P
  c1382 : C1382 P
  c1384 : C1384 P
  c1385 : C1385 P
  c1387 : C1387 P
  c1388 : C1388 P
  c1389 : C1389 P
  c1390 : C1390 P
  c1391 : C1391 P
  c1392 : C1392 P
  c1393 : C1393 P
  c1394 : C1394 P

structure B31 (P : Nat → Prop) : Prop where
  c1396 : C1396 P
  c1397 : C1397 P
  c1398 : C1398 P
  c1405 : C1405 P
  c1406 : C1406 P
  c1407 : C1407 P
  c1409 : C1409 P
  c1410 : C1410 P
  c1411 : C1411 P
  c1412 : C1412 P
  c1413 : C1413 P
  c1415 : C1415 P
  c1416 : C1416 P
  c1418 : C1418 P
  c1420 : C1420 P
  c1424 : C1424 P
  c1425 : C1425 P
  c1427 : C1427 P
  c1428 : C1428 P
  c1429 : C1429 P
  c1430 : C1430 P
  c1431 : C1431 P
  c1432 : C1432 P
  c1433 : C1433 P
  c1434 : C1434 P
  c1437 : C1437 P
  c1438 : C1438 P
  c1439 : C1439 P
  c1440 : C1440 P

structure B32 (P : Nat → Prop) : Prop where
  c1441 : C1441 P
  c1442 : C1442 P
  c1443 : C1443 P
  c1444 : C1444 P
  c1446 : C1446 P
  c1448 : C1448 P
  c1449 : C1449 P
  c1450 : C1450 P
  c1451 : C1451 P
  c1452 : C1452 P
  c1453 : C1453 P
  c1454 : C1454 P
  c1455 : C1455 P
  c1456 : C1456 P
  c1457 : C1457 P
  c1458 : C1458 P
  c1459 : C1459 P
  c1460 : C1460 P
  c1461 : C1461 P
  c1462 : C1462 P
  c1465 : C1465 P
  c1466 : C1466 P
  c1467 : C1467 P
  c1468 : C1468 P
  c1469 : C1469 P
  c1470 : C1470 P
  c1472 : C1472 P
  c1473 : C1473 P
  c1477 : C1477 P
  c1478 : C1478 P
  c1479 : C1479 P
  c1480 : C1480 P
  c1481 : C1481 P
  c1482 : C1482 P
  c1483 : C1483 P
  c1484 : C1484 P
  c1485 : C1485 P

structure B33 (P : Nat → Prop) : Prop where
  c1486 : C1486 P
  c1487 : C1487 P
  c1488 : C1488 P
  c1491 : C1491 P
  c1492 : C1492 P
  c1494 : C1494 P
  c1496 : C1496 P
  c1497 : C1497 P
  c1498 : C1498 P
  c1499 : C1499 P
  c1500 : C1500 P
  c1501 : C1501 P
  c1502 : C1502 P
  c1503 : C1503 P
  c1504 : C1504 P
  c1505 : C1505 P
  c1506 : C1506 P
  c1507 : C1507 P
  c1508 : C1508 P
  c1509 : C1509 P
  c1510 : C1510 P
  c1511 : C1511 P
  c1512 : C1512 P
  c1513 : C1513 P
  c1515 : C1515 P
  c1516 : C1516 P
  c1517 : C1517 P
  c1518 : C1518 P
  c1519 : C1519 P
  c1520 : C1520 P
  c1521 : C1521 P
  c1522 : C1522 P
  c1523 : C1523 P
  c1526 : C1526 P
  c1527 : C1527 P
  c1528 : C1528 P
  c1529 : C1529 P
  c1530 : C1530 P

structure B34 (P : Nat → Prop) : Prop where
  c1531 : C1531 P
  c1532 : C1532 P
  c1533 : C1533 P
  c1534 : C1534 P
  c1535 : C1535 P
  c1537 : C1537 P
  c1538 : C1538 P
  c1539 : C1539 P
  c1540 : C1540 P
  c1541 : C1541 P
  c1542 : C1542 P
  c1543 : C1543 P
  c1544 : C1544 P
  c1545 : C1545 P
  c1547 : C1547 P
  c1548 : C1548 P
  c1549 : C1549 P
  c1550 : C1550 P
  c1551 : C1551 P
  c1552 : C1552 P
  c1553 : C1553 P
  c1554 : C1554 P
  c1555 : C1555 P
  c1558 : C1558 P
  c1561 : C1561 P
  c1562 : C1562 P
  c1563 : C1563 P
  c1564 : C1564 P
  c1565 : C1565 P
  c1566 : C1566 P
  c1567 : C1567 P
  c1568 : C1568 P
  c1570 : C1570 P
  c1571 : C1571 P
  c1572 : C1572 P
  c1574 : C1574 P

structure B35 (P : Nat → Prop) : Prop where
  c1578 : C1578 P
  c1579 : C1579 P
  c1580 : C1580 P
  c1581 : C1581 P
  c1582 : C1582 P
  c1583 : C1583 P
  c1584 : C1584 P
  c1585 : C1585 P
  c1587 : C1587 P
  c1588 : C1588 P
  c1589 : C1589 P
  c1590 : C1590 P
  c1592 : C1592 P
  c1593 : C1593 P
  c1594 : C1594 P
  c1595 : C1595 P
  c1596 : C1596 P
  c1597 : C1597 P
  c1598 : C1598 P
  c1599 : C1599 P
  c1600 : C1600 P
  c1602 : C1602 P
  c1603 : C1603 P
  c1604 : C1604 P
  c1605 : C1605 P
  c1606 : C1606 P
  c1609 : C1609 P
  c1610 : C1610 P
  c1612 : C1612 P
  c1614 : C1614 P
  c1615 : C1615 P
  c1616 : C1616 P
  c1617 : C1617 P
  c1618 : C1618 P
  c1619 : C1619 P
  c1620 : C1620 P

structure B36 (P : Nat → Prop) : Prop where
  c1622 : C1622 P
  c1623 : C1623 P
  c1624 : C1624 P
  c1625 : C1625 P
  c1626 : C1626 P
  c1627 : C1627 P
  c1629 : C1629 P
  c1631 : C1631 P
  c1636 : C1636 P
  c1637 : C1637 P
  c1638 : C1638 P
  c1639 : C1639 P
  c1640 : C1640 P
  c1641 : C1641 P
  c1642 : C1642 P
  c1643 : C1643 P
  c1646 : C1646 P
  c1648 : C1648 P
  c1649 : C1649 P
  c1650 : C1650 P
  c1657 : C1657 P
  c1658 : C1658 P
  c1659 : C1659 P
  c1660 : C1660 P
  c1661 : C1661 P
  c1662 : C1662 P
  c1664 : C1664 P
  c1665 : C1665 P

structure B37 (P : Nat → Prop) : Prop where
  c1666 : C1666 P
  c1667 : C1667 P
  c1668 : C1668 P
  c1669 : C1669 P
  c1670 : C1670 P
  c1671 : C1671 P
  c1675 : C1675 P
  c1677 : C1677 P
  c1679 : C1679 P
  c1680 : C1680 P
  c1683 : C1683 P
  c1684 : C1684 P
  c1685 : C1685 P
  c1686 : C1686 P
  c1687 : C1687 P
  c1688 : C1688 P
  c1689 : C1689 P
  c1690 : C1690 P
  c1693 : C1693 P
  c1694 : C1694 P
  c1695 : C1695 P
  c1696 : C1696 P
  c1697 : C1697 P
  c1698 : C1698 P
  c1700 : C1700 P
  c1701 : C1701 P
  c1702 : C1702 P
  c1704 : C1704 P
  c1705 : C1705 P
  c1709 : C1709 P
  c1710 : C1710 P

structure B38 (P : Nat → Prop) : Prop where
  c1711 : C1711 P
  c1712 : C1712 P
  c1715 : C1715 P
  c1716 : C1716 P
  c1717 : C1717 P
  c1718 : C1718 P
  c1719 : C1719 P
  c1720 : C1720 P
  c1721 : C1721 P
  c1724 : C1724 P
  c1727 : C1727 P
  c1729 : C1729 P
  c1730 : C1730 P
  c1731 : C1731 P
  c1732 : C1732 P
  c1733 : C1733 P
  c1735 : C1735 P
  c1736 : C1736 P
  c1737 : C1737 P
  c1741 : C1741 P
  c1742 : C1742 P
  c1747 : C1747 P
  c1749 : C1749 P
  c1752 : C1752 P
  c1753 : C1753 P
  c1754 : C1754 P
  c1755 : C1755 P

structure B39 (P : Nat → Prop) : Prop where
  c1757 : C1757 P
  c1758 : C1758 P
  c1759 : C1759 P
  c1765 : C1765 P
  c1766 : C1766 P
  c1770 : C1770 P
  c1771 : C1771 P
  c1772 : C1772 P
  c1773 : C1773 P
  c1775 : C1775 P
  c1776 : C1776 P
  c1779 : C1779 P
  c1780 : C1780 P
  c1783 : C1783 P
  c1784 : C1784 P
  c1785 : C1785 P
  c1786 : C1786 P
  c1788 : C1788 P
  c1789 : C1789 P
  c1792 : C1792 P
  c1793 : C1793 P
  c1794 : C1794 P
  c1795 : C1795 P
  c1799 : C1799 P

structure B40 (P : Nat → Prop) : Prop where
  c1803 : C1803 P
  c1805 : C1805 P
  c1808 : C1808 P
  c1809 : C1809 P
  c1810 : C1810 P
  c1811 : C1811 P
  c1812 : C1812 P
  c1813 : C1813 P
  c1814 : C1814 P
  c1816 : C1816 P
  c1817 : C1817 P
  c1823 : C1823 P
  c1826 : C1826 P
  c1827 : C1827 P
  c1829 : C1829 P
  c1831 : C1831 P
  c1833 : C1833 P
  c1835 : C1835 P
  c1836 : C1836 P
  c1837 : C1837 P
  c1838 : C1838 P
  c1839 : C1839 P
  c1840 : C1840 P
  c1841 : C1841 P
  c1842 : C1842 P
  c1843 : C1843 P
  c1844 : C1844 P
  c1845 : C1845 P

structure B41 (P : Nat → Prop) : Prop where
  c1846 : C1846 P
  c1847 : C1847 P
  c1848 : C1848 P
  c1850 : C1850 P
  c1851 : C1851 P
  c1852 : C1852 P
  c1853 : C1853 P
  c1857 : C1857 P
  c1858 : C1858 P
  c1859 : C1859 P
  c1860 : C1860 P
  c1861 : C1861 P
  c1862 : C1862 P
  c1864 : C1864 P
  c1865 : C1865 P
  c1866 : C1866 P
  c1871 : C1871 P
  c1872 : C1872 P
  c1874 : C1874 P
  c1876 : C1876 P
  c1877 : C1877 P
  c1878 : C1878 P
  c1879 : C1879 P
  c1880 : C1880 P
  c1881 : C1881 P
  c1882 : C1882 P
  c1883 : C1883 P
  c1886 : C1886 P
  c1889 : C1889 P
  c1890 : C1890 P

structure B42 (P : Nat → Prop) : Prop where
  c1891 : C1891 P
  c1892 : C1892 P
  c1895 : C1895 P
  c1896 : C1896 P
  c1897 : C1897 P
  c1902 : C1902 P
  c1903 : C1903 P
  c1904 : C1904 P
  c1905 : C1905 P
  c1906 : C1906 P
  c1907 : C1907 P
  c1908 : C1908 P
  c1909 : C1909 P
  c1910 : C1910 P
  c1913 : C1913 P
  c1915 : C1915 P
  c1916 : C1916 P
  c1919 : C1919 P
  c1920 : C1920 P
  c1922 : C1922 P
  c1924 : C1924 P
  c1925 : C1925 P
  c1927 : C1927 P
  c1928 : C1928 P
  c1932 : C1932 P
  c1933 : C1933 P
  c1934 : C1934 P

structure B43 (P : Nat → Prop) : Prop where
  c1936 : C1936 P
  c1937 : C1937 P
  c1938 : C1938 P
  c1942 : C1942 P
  c1943 : C1943 P
  c1945 : C1945 P
  c1946 : C1946 P
  c1947 : C1947 P
  c1948 : C1948 P
  c1949 : C1949 P
  c1950 : C1950 P
  c1952 : C1952 P
  c1953 : C1953 P
  c1954 : C1954 P
  c1955 : C1955 P
  c1957 : C1957 P
  c1958 : C1958 P
  c1959 : C1959 P
  c1960 : C1960 P
  c1961 : C1961 P
  c1962 : C1962 P
  c1963 : C1963 P
  c1964 : C1964 P
  c1965 : C1965 P
  c1966 : C1966 P
  c1967 : C1967 P
  c1968 : C1968 P
  c1969 : C1969 P
  c1970 : C1970 P
  c1971 : C1971 P
  c1972 : C1972 P
  c1973 : C1973 P
  c1974 : C1974 P
  c1976 : C1976 P
  c1978 : C1978 P
  c1979 : C1979 P

structure B44 (P : Nat → Prop) : Prop where
  c1983 : C1983 P
  c1984 : C1984 P
  c1985 : C1985 P
  c1986 : C1986 P
  c1987 : C1987 P
  c1988 : C1988 P
  c1989 : C1989 P
  c1992 : C1992 P
  c1993 : C1993 P
  c1995 : C1995 P
  c1996 : C1996 P
  c1997 : C1997 P
  c2002 : C2002 P
  c2004 : C2004 P
  c2005 : C2005 P
  c2007 : C2007 P
  c2008 : C2008 P
  c2009 : C2009 P
  c2010 : C2010 P
  c2013 : C2013 P
  c2014 : C2014 P
  c2016 : C2016 P
  c2017 : C2017 P
  c2018 : C2018 P
  c2021 : C2021 P
  c2023 : C2023 P

structure B45 (P : Nat → Prop) : Prop where
  c2029 : C2029 P
  c2030 : C2030 P
  c2031 : C2031 P
  c2032 : C2032 P
  c2033 : C2033 P
  c2034 : C2034 P
  c2036 : C2036 P
  c2037 : C2037 P
  c2039 : C2039 P
  c2041 : C2041 P
  c2042 : C2042 P
  c2043 : C2043 P
  c2045 : C2045 P
  c2046 : C2046 P
  c2048 : C2048 P
  c2049 : C2049 P
  c2050 : C2050 P
  c2051 : C2051 P
  c2052 : C2052 P
  c2055 : C2055 P
  c2056 : C2056 P
  c2058 : C2058 P
  c2059 : C2059 P
  c2061 : C2061 P
  c2064 : C2064 P
  c2066 : C2066 P
  c2069 : C2069 P
  c2070 : C2070 P

structure B46 (P : Nat → Prop) : Prop where
  c2073 : C2073 P
  c2074 : C2074 P
  c2075 : C2075 P
  c2080 : C2080 P
  c2081 : C2081 P
  c2082 : C2082 P
  c2083 : C2083 P
  c2084 : C2084 P
  c2085 : C2085 P
  c2087 : C2087 P
  c2088 : C2088 P
  c2089 : C2089 P
  c2091 : C2091 P
  c2093 : C2093 P
  c2094 : C2094 P
  c2095 : C2095 P
  c2097 : C2097 P
  c2099 : C2099 P
  c2100 : C2100 P
  c2104 : C2104 P
  c2105 : C2105 P
  c2107 : C2107 P
  c2108 : C2108 P
  c2112 : C2112 P
  c2113 : C2113 P
  c2114 : C2114 P
  c2115 : C2115 P

structure B47 (P : Nat → Prop) : Prop where
  c2116 : C2116 P
  c2117 : C2117 P
  c2119 : C2119 P
  c2120 : C2120 P
  c2121 : C2121 P
  c2122 : C2122 P
  c2123 : C2123 P
  c2124 : C2124 P
  c2125 : C2125 P
  c2126 : C2126 P
  c2127 : C2127 P
  c2128 : C2128 P
  c2129 : C2129 P
  c2131 : C2131 P
  c2132 : C2132 P
  c2135 : C2135 P
  c2137 : C2137 P
  c2138 : C2138 P
  c2139 : C2139 P
  c2140 : C2140 P
  c2141 : C2141 P
  c2142 : C2142 P
  c2143 : C2143 P
  c2144 : C2144 P
  c2145 : C2145 P
  c2146 : C2146 P
  c2147 : C2147 P
  c2148 : C2148 P
  c2149 : C2149 P
  c2150 : C2150 P
  c2151 : C2151 P
  c2152 : C2152 P
  c2153 : C2153 P
  c2156 : C2156 P
  c2159 : C2159 P
  c2160 : C2160 P

structure B48 (P : Nat → Prop) : Prop where
  c2161 : C2161 P
  c2162 : C2162 P
  c2163 : C2163 P
  c2164 : C2164 P
  c2165 : C2165 P
  c2166 : C2166 P
  c2167 : C2167 P
  c2168 : C2168 P
  c2171 : C2171 P
  c2172 : C2172 P
  c2173 : C2173 P
  c2174 : C2174 P
  c2175 : C2175 P
  c2177 : C2177 P
  c2178 : C2178 P
  c2181 : C2181 P
  c2182 : C2182 P
  c2183 : C2183 P
  c2184 : C2184 P
  c2185 : C2185 P
  c2186 : C2186 P
  c2187 : C2187 P
  c2188 : C2188 P
  c2189 : C2189 P
  c2190 : C2190 P
  c2191 : C2191 P
  c2192 : C2192 P
  c2193 : C2193 P
  c2194 : C2194 P
  c2195 : C2195 P
  c2197 : C2197 P
  c2198 : C2198 P
  c2199 : C2199 P
  c2200 : C2200 P
  c2203 : C2203 P
  c2204 : C2204 P

structure B49 (P : Nat → Prop) : Prop where
  c2206 : C2206 P
  c2210 : C2210 P
  c2211 : C2211 P
  c2213 : C2213 P
  c2214 : C2214 P
  c2216 : C2216 P
  c2217 : C2217 P
  c2218 : C2218 P
  c2219 : C2219 P
  c2222 : C2222 P
  c2223 : C2223 P
  c2225 : C2225 P
  c2228 : C2228 P
  c2229 : C2229 P
  c2231 : C2231 P
  c2232 : C2232 P
  c2233 : C2233 P
  c2234 : C2234 P
  c2235 : C2235 P
  c2237 : C2237 P
  c2238 : C2238 P
  c2240 : C2240 P
  c2241 : C2241 P
  c2242 : C2242 P
  c2245 : C2245 P
  c2246 : C2246 P
  c2248 : C2248 P
  c2249 : C2249 P
  c2250 : C2250 P

structure B50 (P : Nat → Prop) : Prop where
  c2251 : C2251 P
  c2252 : C2252 P
  c2253 : C2253 P
  c2254 : C2254 P
  c2255 : C2255 P
  c2256 : C2256 P
  c2257 : C2257 P
  c2258 : C2258 P
  c2259 : C2259 P
  c2260 : C2260 P
  c2261 : C2261 P
  c2262 : C2262 P
  c2263 : C2263 P
  c2264 : C2264 P
  c2265 : C2265 P
  c2266 : C2266 P
  c2267 : C2267 P
  c2268 : C2268 P
  c2269 : C2269 P
  c2270 : C2270 P
  c2271 : C2271 P
  c2272 : C2272 P
  c2273 : C2273 P
  c2275 : C2275 P
  c2276 : C2276 P
  c2277 : C2277 P
  c2278 : C2278 P
  c2279 : C2279 P
  c2280 : C2280 P
  c2281 : C2281 P
  c2282 : C2282 P
  c2283 : C2283 P
  c2285 : C2285 P
  c2288 : C2288 P
  c2289 : C2289 P
  c2290 : C2290 P
  c2291 : C2291 P
  c2292 : C2292 P
  c2293 : C2293 P
  c2294 : C2294 P
  c2295 : C2295 P

structure B51 (P : Nat → Prop) : Prop where
  c2296 : C2296 P
  c2297 : C2297 P
  c2298 : C2298 P
  c2299 : C2299 P
  c2302 : C2302 P
  c2303 : C2303 P
  c2304 : C2304 P
  c2305 : C2305 P
  c2306 : C2306 P
  c2307 : C2307 P
  c2308 : C2308 P
  c2309 : C2309 P
  c2310 : C2310 P
  c2311 : C2311 P
  c2312 : C2312 P
  c2313 : C2313 P
  c2315 : C2315 P
  c2316 : C2316 P
  c2317 : C2317 P
  c2319 : C2319 P
  c2320 : C2320 P
  c2321 : C2321 P
  c2322 : C2322 P
  c2323 : C2323 P
  c2324 : C2324 P
  c2325 : C2325 P
  c2326 : C2326 P
  c2327 : C2327 P
  c2328 : C2328 P
  c2329 : C2329 P
  c2330 : C2330 P
  c2331 : C2331 P
  c2332 : C2332 P
  c2333 : C2333 P
  c2337 : C2337 P
  c2338 : C2338 P
  c2340 : C2340 P

structure B52 (P : Nat → Prop) : Prop where
  c2342 : C2342 P
  c2343 : C2343 P
  c2344 : C2344 P
  c2345 : C2345 P
  c2346 : C2346 P
  c2347 : C2347 P
  c2348 : C2348 P
  c2349 : C2349 P
  c2350 : C2350 P
  c2351 : C2351 P
  c2352 : C2352 P
  c2353 : C2353 P
  c2354 : C2354 P
  c2355 : C2355 P
  c2356 : C2356 P
  c2357 : C2357 P
  c2358 : C2358 P
  c2359 : C2359 P
  c2361 : C2361 P
  c2362 : C2362 P
  c2365 : C2365 P
  c2366 : C2366 P
  c2367 : C2367 P
  c2368 : C2368 P
  c2371 : C2371 P
  c2375 : C2375 P
  c2376 : C2376 P
  c2377 : C2377 P
  c2378 : C2378 P
  c2380 : C2380 P
  c2383 : C2383 P
  c2384 : C2384 P
  c2385 : C2385 P

structure B53 (P : Nat → Prop) : Prop where
  c2386 : C2386 P
  c2388 : C2388 P
  c2391 : C2391 P
  c2392 : C2392 P
  c2393 : C2393 P
  c2407 : C2407 P
  c2409 : C2409 P
  c2410 : C2410 P
  c2412 : C2412 P
  c2415 : C2415 P
  c2416 : C2416 P
  c2417 : C2417 P
  c2418 : C2418 P
  c2425 : C2425 P
  c2430 : C2430 P

structure B54 (P : Nat → Prop) : Prop where
  c2435 : C2435 P
  c2436 : C2436 P
  c2440 : C2440 P
  c2447 : C2447 P
  c2449 : C2449 P
  c2450 : C2450 P
  c2451 : C2451 P
  c2452 : C2452 P
  c2453 : C2453 P
  c2454 : C2454 P
  c2456 : C2456 P
  c2459 : C2459 P
  c2461 : C2461 P
  c2470 : C2470 P
  c2471 : C2471 P
  c2473 : C2473 P
  c2474 : C2474 P
  c2475 : C2475 P

structure B55 (P : Nat → Prop) : Prop where
  c2476 : C2476 P
  c2478 : C2478 P
  c2481 : C2481 P
  c2483 : C2483 P
  c2484 : C2484 P
  c2485 : C2485 P
  c2486 : C2486 P
  c2487 : C2487 P
  c2488 : C2488 P
  c2491 : C2491 P
  c2499 : C2499 P
  c2500 : C2500 P
  c2506 : C2506 P
  c2507 : C2507 P
  c2508 : C2508 P
  c2515 : C2515 P
  c2516 : C2516 P

structure B56 (P : Nat → Prop) : Prop where
  c2524 : C2524 P
  c2525 : C2525 P
  c2527 : C2527 P
  c2529 : C2529 P
  c2533 : C2533 P
  c2536 : C2536 P
  c2538 : C2538 P
  c2539 : C2539 P
  c2543 : C2543 P
  c2544 : C2544 P
  c2545 : C2545 P
  c2546 : C2546 P
  c2547 : C2547 P
  c2548 : C2548 P
  c2549 : C2549 P
  c2550 : C2550 P
  c2551 : C2551 P
  c2552 : C2552 P
  c2553 : C2553 P
  c2554 : C2554 P
  c2556 : C2556 P
  c2557 : C2557 P

structure B57 (P : Nat → Prop) : Prop where
  c2569 : C2569 P
  c2570 : C2570 P
  c2571 : C2571 P
  c2572 : C2572 P
  c2579 : C2579 P
  c2580 : C2580 P
  c2581 : C2581 P
  c2585 : C2585 P
  c2586 : C2586 P
  c2587 : C2587 P
  c2594 : C2594 P
  c2595 : C2595 P
  c2596 : C2596 P
  c2597 : C2597 P
  c2598 : C2598 P
  c2599 : C2599 P
  c2602 : C2602 P
  c2603 : C2603 P
  c2604 : C2604 P
  c2605 : C2605 P
  c2606 : C2606 P
  c2607 : C2607 P
  c2608 : C2608 P
  c2609 : C2609 P
  c2610 : C2610 P

structure B58 (P : Nat → Prop) : Prop where
  c2611 : C2611 P
  c2612 : C2612 P
  c2615 : C2615 P
  c2616 : C2616 P
  c2621 : C2621 P
  c2635 : C2635 P
  c2639 : C2639 P
  c2643 : C2643 P
  c2644 : C2644 P
  c2648 : C2648 P
  c2649 : C2649 P
  c2650 : C2650 P
  c2652 : C2652 P
  c2653 : C2653 P

structure B59 (P : Nat → Prop) : Prop where
  c2656 : C2656 P
  c2658 : C2658 P
  c2659 : C2659 P
  c2660 : C2660 P
  c2662 : C2662 P
  c2664 : C2664 P
  c2666 : C2666 P
  c2667 : C2667 P
  c2669 : C2669 P
  c2670 : C2670 P
  c2671 : C2671 P
  c2674 : C2674 P
  c2675 : C2675 P
  c2677 : C2677 P
  c2683 : C2683 P
  c2685 : C2685 P
  c2691 : C2691 P
  c2692 : C2692 P
  c2694 : C2694 P
  c2699 : C2699 P

structure B60 (P : Nat → Prop) : Prop where
  c2704 : C2704 P
  c2707 : C2707 P
  c2708 : C2708 P
  c2709 : C2709 P
  c2710 : C2710 P
  c2714 : C2714 P
  c2715 : C2715 P
  c2716 : C2716 P
  c2719 : C2719 P
  c2723 : C2723 P
  c2726 : C2726 P
  c2735 : C2735 P
  c2736 : C2736 P
  c2739 : C2739 P
  c2740 : C2740 P
  c2741 : C2741 P
  c2744 : C2744 P
  c2745 : C2745 P

structure B61 (P : Nat → Prop) : Prop where
  c2746 : C2746 P
  c2747 : C2747 P
  c2749 : C2749 P
  c2750 : C2750 P
  c2753 : C2753 P
  c2760 : C2760 P
  c2761 : C2761 P
  c2771 : C2771 P
  c2772 : C2772 P
  c2773 : C2773 P
  c2774 : C2774 P
  c2775 : C2775 P
  c2776 : C2776 P
  c2777 : C2777 P
  c2778 : C2778 P
  c2779 : C2779 P
  c2780 : C2780 P
  c2781 : C2781 P
  c2782 : C2782 P
  c2784 : C2784 P
  c2785 : C2785 P
  c2786 : C2786 P
  c2788 : C2788 P
  c2790 : C2790 P

structure B62 (P : Nat → Prop) : Prop where
  c2791 : C2791 P
  c2792 : C2792 P
  c2794 : C2794 P
  c2797 : C2797 P
  c2798 : C2798 P
  c2799 : C2799 P
  c2800 : C2800 P
  c2803 : C2803 P
  c2804 : C2804 P
  c2808 : C2808 P
  c2809 : C2809 P
  c2811 : C2811 P
  c2812 : C2812 P
  c2816 : C2816 P
  c2821 : C2821 P
  c2822 : C2822 P
  c2823 : C2823 P
  c2824 : C2824 P
  c2831 : C2831 P
  c2834 : C2834 P

structure B63 (P : Nat → Prop) : Prop where
  c2838 : C2838 P
  c2839 : C2839 P
  c2845 : C2845 P
  c2847 : C2847 P
  c2853 : C2853 P
  c2854 : C2854 P
  c2855 : C2855 P
  c2857 : C2857 P
  c2859 : C2859 P
  c2863 : C2863 P
  c2864 : C2864 P
  c2868 : C2868 P
  c2870 : C2870 P
  c2874 : C2874 P
  c2875 : C2875 P
  c2876 : C2876 P
  c2877 : C2877 P
  c2880 : C2880 P

structure B64 (P : Nat → Prop) : Prop where
  c2883 : C2883 P

structure D0 (P : Nat → Prop) : Prop where
  c2887 : C2887 P
  c2888 : C2888 P
  c2889 : C2889 P
  c2890 : C2890 P
  c2891 : C2891 P
  c2892 : C2892 P
  c2894 : C2894 P
  c2895 : C2895 P
  c2896 : C2896 P
  c2897 : C2897 P
  c2898 : C2898 P
  c2899 : C2899 P
  c2900 : C2900 P
  c2901 : C2901 P
  c2902 : C2902 P
  c2903 : C2903 P
  c2904 : C2904 P
  c2907 : C2907 P
  c2911 : C2911 P
  c2912 : C2912 P
  c2913 : C2913 P
  c2914 : C2914 P
  c2915 : C2915 P
  c2916 : C2916 P
  c2917 : C2917 P
  c2918 : C2918 P
  c2919 : C2919 P
  c2920 : C2920 P
  c2921 : C2921 P
  c2922 : C2922 P
  c2923 : C2923 P
  c2924 : C2924 P

structure D1 (P : Nat → Prop) : Prop where
  c2926 : C2926 P
  c2927 : C2927 P
  c2928 : C2928 P
  c2929 : C2929 P
  c2930 : C2930 P
  c2932 : C2932 P
  c2933 : C2933 P
  c2936 : C2936 P
  c2937 : C2937 P
  c2938 : C2938 P
  c2939 : C2939 P
  c2940 : C2940 P
  c2941 : C2941 P
  c2942 : C2942 P
  c2943 : C2943 P
  c2944 : C2944 P
  c2946 : C2946 P
  c2947 : C2947 P
  c2948 : C2948 P
  c2949 : C2949 P
  c2951 : C2951 P
  c2952 : C2952 P
  c2953 : C2953 P
  c2954 : C2954 P
  c2956 : C2956 P
  c2957 : C2957 P
  c2959 : C2959 P
  c2960 : C2960 P
  c2961 : C2961 P
  c2962 : C2962 P
  c2963 : C2963 P
  c2964 : C2964 P

structure D2 (P : Nat → Prop) : Prop where
  c2965 : C2965 P
  c2968 : C2968 P
  c2969 : C2969 P
  c2970 : C2970 P
  c2971 : C2971 P
  c2972 : C2972 P
  c2973 : C2973 P
  c2976 : C2976 P
  c2977 : C2977 P
  c2978 : C2978 P
  c2979 : C2979 P
  c2980 : C2980 P
  c2981 : C2981 P
  c2984 : C2984 P
  c2985 : C2985 P
  c2987 : C2987 P
  c2988 : C2988 P
  c2989 : C2989 P
  c2990 : C2990 P
  c2991 : C2991 P
  c2993 : C2993 P
  c2994 : C2994 P
  c2995 : C2995 P
  c2996 : C2996 P
  c2997 : C2997 P
  c2998 : C2998 P
  c2999 : C2999 P
  c3000 : C3000 P
  c3001 : C3001 P
  c3002 : C3002 P
  c3003 : C3003 P
  c3004 : C3004 P

structure D3 (P : Nat → Prop) : Prop where
  c3005 : C3005 P
  c3006 : C3006 P
  c3007 : C3007 P
  c3008 : C3008 P
  c3009 : C3009 P
  c3010 : C3010 P
  c3011 : C3011 P
  c3012 : C3012 P
  c3014 : C3014 P
  c3015 : C3015 P
  c3016 : C3016 P
  c3017 : C3017 P
  c3018 : C3018 P
  c3019 : C3019 P
  c3020 : C3020 P
  c3021 : C3021 P
  c3022 : C3022 P
  c3023 : C3023 P
  c3024 : C3024 P
  c3025 : C3025 P
  c3026 : C3026 P
  c3027 : C3027 P
  c3028 : C3028 P
  c3029 : C3029 P
  c3030 : C3030 P
  c3031 : C3031 P
  c3032 : C3032 P
  c3034 : C3034 P
  c3035 : C3035 P
  c3036 : C3036 P
  c3037 : C3037 P
  c3038 : C3038 P

structure D4 (P : Nat → Prop) : Prop where
  c3039 : C3039 P
  c3040 : C3040 P
  c3041 : C3041 P
  c3044 : C3044 P
  c3045 : C3045 P
  c3050 : C3050 P
  c3053 : C3053 P
  c3054 : C3054 P
  c3055 : C3055 P
  c3056 : C3056 P
  c3057 : C3057 P
  c3058 : C3058 P
  c3059 : C3059 P
  c3060 : C3060 P
  c3061 : C3061 P
  c3062 : C3062 P
  c3063 : C3063 P
  c3064 : C3064 P
  c3065 : C3065 P
  c3066 : C3066 P
  c3067 : C3067 P
  c3068 : C3068 P
  c3069 : C3069 P
  c3070 : C3070 P
  c3073 : C3073 P
  c3074 : C3074 P
  c3076 : C3076 P
  c3079 : C3079 P
  c3080 : C3080 P
  c3084 : C3084 P
  c3088 : C3088 P
  c3091 : C3091 P

structure D5 (P : Nat → Prop) : Prop where
  c3093 : C3093 P
  c3098 : C3098 P
  c3099 : C3099 P
  c3100 : C3100 P
  c3101 : C3101 P
  c3102 : C3102 P
  c3103 : C3103 P
  c3104 : C3104 P
  c3105 : C3105 P
  c3106 : C3106 P
  c3107 : C3107 P
  c3110 : C3110 P
  c3113 : C3113 P
  c3116 : C3116 P
  c3117 : C3117 P
  c3119 : C3119 P
  c3120 : C3120 P
  c3121 : C3121 P
  c3122 : C3122 P
  c3123 : C3123 P
  c3124 : C3124 P
  c3125 : C3125 P
  c3126 : C3126 P
  c3127 : C3127 P
  c3128 : C3128 P
  c3130 : C3130 P
  c3132 : C3132 P
  c3133 : C3133 P
  c3135 : C3135 P
  c3136 : C3136 P
  c3137 : C3137 P
  c3138 : C3138 P

structure D6 (P : Nat → Prop) : Prop where
  c3139 : C3139 P
  c3140 : C3140 P
  c3141 : C3141 P
  c3142 : C3142 P
  c3143 : C3143 P
  c3144 : C3144 P
  c3145 : C3145 P
  c3146 : C3146 P
  c3147 : C3147 P
  c3148 : C3148 P
  c3149 : C3149 P
  c3150 : C3150 P
  c3151 : C3151 P
  c3152 : C3152 P
  c3153 : C3153 P
  c3154 : C3154 P
  c3155 : C3155 P
  c3156 : C3156 P
  c3157 : C3157 P
  c3158 : C3158 P
  c3159 : C3159 P
  c3160 : C3160 P
  c3161 : C3161 P
  c3162 : C3162 P
  c3163 : C3163 P
  c3164 : C3164 P
  c3165 : C3165 P
  c3166 : C3166 P
  c3167 : C3167 P
  c3168 : C3168 P
  c3169 : C3169 P
  c3170 : C3170 P

structure D7 (P : Nat → Prop) : Prop where
  c3171 : C3171 P
  c3172 : C3172 P
  c3173 : C3173 P
  c3174 : C3174 P
  c3175 : C3175 P
  c3176 : C3176 P
  c3177 : C3177 P
  c3178 : C3178 P
  c3179 : C3179 P
  c3180 : C3180 P
  c3181 : C3181 P
  c3182 : C3182 P
  c3183 : C3183 P
  c3184 : C3184 P
  c3185 : C3185 P
  c3186 : C3186 P
  c3187 : C3187 P
  c3233 : C3233 P
  c3234 : C3234 P
  c3235 : C3235 P
  c3236 : C3236 P
  c3237 : C3237 P
  c3238 : C3238 P
  c3239 : C3239 P
  c3241 : C3241 P
  c3242 : C3242 P
  c3243 : C3243 P
  c3244 : C3244 P
  c3247 : C3247 P
  c3248 : C3248 P
  c3249 : C3249 P
  c3250 : C3250 P

structure D8 (P : Nat → Prop) : Prop where
  c3251 : C3251 P
  c3252 : C3252 P
  c3253 : C3253 P
  c3254 : C3254 P
  c3256 : C3256 P
  c3257 : C3257 P
  c3258 : C3258 P
  c3259 : C3259 P
  c3261 : C3261 P
  c3262 : C3262 P
  c3276 : C3276 P
  c3277 : C3277 P
  c3278 : C3278 P
  c3279 : C3279 P
  c3280 : C3280 P
  c3281 : C3281 P
  c3282 : C3282 P
  c3284 : C3284 P
  c3285 : C3285 P
  c3286 : C3286 P
  c3287 : C3287 P
  c3290 : C3290 P
  c3291 : C3291 P
  c3292 : C3292 P
  c3293 : C3293 P
  c3294 : C3294 P
  c3295 : C3295 P
  c3296 : C3296 P
  c3297 : C3297 P
  c3299 : C3299 P
  c3300 : C3300 P
  c3301 : C3301 P

structure D9 (P : Nat → Prop) : Prop where
  c3302 : C3302 P
  c3305 : C3305 P
  c3306 : C3306 P
  c3307 : C3307 P
  c3308 : C3308 P
  c3309 : C3309 P
  c3310 : C3310 P
  c3311 : C3311 P
  c3312 : C3312 P
  c3313 : C3313 P
  c3314 : C3314 P
  c3315 : C3315 P
  c3316 : C3316 P
  c3317 : C3317 P
  c3318 : C3318 P
  c3320 : C3320 P
  c3337 : C3337 P
  c3338 : C3338 P
  c3339 : C3339 P
  c3349 : C3349 P
  c3350 : C3350 P
  c3352 : C3352 P
  c3355 : C3355 P
  c3356 : C3356 P
  c3360 : C3360 P
  c3366 : C3366 P
  c3371 : C3371 P
  c3372 : C3372 P
  c3373 : C3373 P
  c3375 : C3375 P
  c3378 : C3378 P
  c3383 : C3383 P

structure D10 (P : Nat → Prop) : Prop where
  c3384 : C3384 P
  c3385 : C3385 P
  c3387 : C3387 P
  c3390 : C3390 P
  c3391 : C3391 P
  c3394 : C3394 P
  c3395 : C3395 P
  c3396 : C3396 P
  c3397 : C3397 P
  c3403 : C3403 P
  c3408 : C3408 P
  c3410 : C3410 P
  c3411 : C3411 P
  c3413 : C3413 P
  c3414 : C3414 P
  c3415 : C3415 P
  c3419 : C3419 P
  c3422 : C3422 P
  c3424 : C3424 P
  c3425 : C3425 P
  c3426 : C3426 P
  c3427 : C3427 P
  c3430 : C3430 P
  c3431 : C3431 P
  c3432 : C3432 P
  c3436 : C3436 P
  c3437 : C3437 P
  c3438 : C3438 P
  c3439 : C3439 P
  c3440 : C3440 P
  c3441 : C3441 P
  c3442 : C3442 P

structure D11 (P : Nat → Prop) : Prop where
  c3443 : C3443 P
  c3445 : C3445 P
  c3446 : C3446 P
  c3447 : C3447 P
  c3448 : C3448 P
  c3449 : C3449 P
  c3452 : C3452 P
  c3453 : C3453 P
  c3454 : C3454 P
  c3455 : C3455 P
  c3457 : C3457 P
  c3458 : C3458 P
  c3459 : C3459 P
  c3460 : C3460 P
  c3461 : C3461 P
  c3462 : C3462 P
  c3463 : C3463 P
  c3464 : C3464 P
  c3466 : C3466 P
  c3469 : C3469 P
  c3473 : C3473 P
  c3475 : C3475 P
  c3476 : C3476 P
  c3481 : C3481 P
  c3482 : C3482 P
  c3496 : C3496 P
  c3504 : C3504 P
  c3552 : C3552 P
  c3553 : C3553 P
  c3556 : C3556 P
  c3561 : C3561 P
  c3569 : C3569 P

structure D12 (P : Nat → Prop) : Prop where
  c3572 : C3572 P
  c3597 : C3597 P
  c3598 : C3598 P
  c3599 : C3599 P
  c3601 : C3601 P
  c3616 : C3616 P
  c3617 : C3617 P
  c3622 : C3622 P
  c3624 : C3624 P
  c3637 : C3637 P
  c3640 : C3640 P
  c3642 : C3642 P
  c3659 : C3659 P
  c3660 : C3660 P
  c3662 : C3662 P
  c3665 : C3665 P
  c3666 : C3666 P
  c3668 : C3668 P
  c3669 : C3669 P
  c3679 : C3679 P
  c3698 : C3698 P
  c3703 : C3703 P
  c3717 : C3717 P
  c3718 : C3718 P
  c3720 : C3720 P
  c3739 : C3739 P
  c3740 : C3740 P
  c3757 : C3757 P
  c3758 : C3758 P
  c3760 : C3760 P
  c3761 : C3761 P
  c3767 : C3767 P

structure D13 (P : Nat → Prop) : Prop where
  c3769 : C3769 P
  c3770 : C3770 P
  c3771 : C3771 P
  c3772 : C3772 P
  c3773 : C3773 P
  c3774 : C3774 P
  c3775 : C3775 P
  c3776 : C3776 P
  c3777 : C3777 P
  c3778 : C3778 P
  c3779 : C3779 P
  c3780 : C3780 P
  c3781 : C3781 P
  c3782 : C3782 P
  c3783 : C3783 P
  c3784 : C3784 P
  c3785 : C3785 P
  c3786 : C3786 P
  c3787 : C3787 P
  c3788 : C3788 P
  c3789 : C3789 P
  c3790 : C3790 P
  c3791 : C3791 P
  c3792 : C3792 P
  c3793 : C3793 P
  c3794 : C3794 P
  c3795 : C3795 P
  c3796 : C3796 P
  c3797 : C3797 P
  c3798 : C3798 P
  c3799 : C3799 P
  c3800 : C3800 P

structure D14 (P : Nat → Prop) : Prop where
  c3801 : C3801 P
  c3802 : C3802 P
  c3803 : C3803 P
  c3804 : C3804 P
  c3805 : C3805 P
  c3806 : C3806 P
  c3807 : C3807 P
  c3808 : C3808 P
  c3809 : C3809 P
  c3810 : C3810 P
  c3811 : C3811 P
  c3813 : C3813 P
  c3814 : C3814 P
  c3816 : C3816 P
  c3822 : C3822 P
  c3824 : C3824 P
  c3828 : C3828 P
  c3831 : C3831 P
  c3834 : C3834 P
  c3835 : C3835 P
  c3837 : C3837 P
  c3841 : C3841 P
  c3846 : C3846 P
  c3847 : C3847 P
  c3848 : C3848 P
  c3849 : C3849 P
  c3850 : C3850 P
  c3851 : C3851 P
  c3852 : C3852 P
  c3853 : C3853 P
  c3854 : C3854 P
  c3855 : C3855 P

structure D15 (P : Nat → Prop) : Prop where
  c3856 : C3856 P
  c3857 : C3857 P
  c3858 : C3858 P
  c3859 : C3859 P
  c3860 : C3860 P
  c3861 : C3861 P
  c3862 : C3862 P
  c3863 : C3863 P
  c3864 : C3864 P
  c3865 : C3865 P
  c3866 : C3866 P
  c3873 : C3873 P
  c3874 : C3874 P
  c3875 : C3875 P
  c3876 : C3876 P
  c3877 : C3877 P
  c3878 : C3878 P
  c3879 : C3879 P
  c3880 : C3880 P
  c3881 : C3881 P
  c3882 : C3882 P
  c3883 : C3883 P
  c3884 : C3884 P
  c3887 : C3887 P
  c3888 : C3888 P
  c3889 : C3889 P
  c3890 : C3890 P
  c3899 : C3899 P
  c3900 : C3900 P
  c3901 : C3901 P
  c3902 : C3902 P
  c3903 : C3903 P

structure D16 (P : Nat → Prop) : Prop where
  c3904 : C3904 P
  c3905 : C3905 P
  c3906 : C3906 P
  c3907 : C3907 P
  c3908 : C3908 P
  c3909 : C3909 P
  c3910 : C3910 P
  c3911 : C3911 P
  c3912 : C3912 P
  c3913 : C3913 P
  c3914 : C3914 P
  c3915 : C3915 P
  c3916 : C3916 P
  c3917 : C3917 P
  c3918 : C3918 P
  c3919 : C3919 P
  c3920 : C3920 P
  c3921 : C3921 P
  c3924 : C3924 P
  c3925 : C3925 P
  c3926 : C3926 P
  c3930 : C3930 P
  c3938 : C3938 P
  c3939 : C3939 P
  c3949 : C3949 P
  c3950 : C3950 P
  c3953 : C3953 P
  c3954 : C3954 P
  c3955 : C3955 P
  c3956 : C3956 P
  c3957 : C3957 P
  c3960 : C3960 P

structure D17 (P : Nat → Prop) : Prop where
  c3969 : C3969 P
  c3970 : C3970 P
  c3971 : C3971 P
  c3972 : C3972 P
  c3973 : C3973 P
  c3974 : C3974 P
  c3975 : C3975 P
  c3976 : C3976 P
  c3977 : C3977 P
  c3980 : C3980 P
  c3981 : C3981 P
  c3982 : C3982 P
  c3983 : C3983 P
  c3984 : C3984 P
  c3991 : C3991 P
  c3992 : C3992 P
  c4006 : C4006 P
  c4007 : C4007 P
  c4008 : C4008 P
  c4009 : C4009 P
  c4010 : C4010 P
  c4015 : C4015 P
  c4016 : C4016 P
  c4026 : C4026 P
  c4027 : C4027 P
  c4028 : C4028 P
  c4029 : C4029 P
  c4030 : C4030 P
  c4031 : C4031 P
  c4032 : C4032 P
  c4034 : C4034 P
  c4035 : C4035 P

structure D18 (P : Nat → Prop) : Prop where
  c4036 : C4036 P
  c4037 : C4037 P
  c4038 : C4038 P
  c4047 : C4047 P
  c4055 : C4055 P
  c4056 : C4056 P
  c4057 : C4057 P
  c4058 : C4058 P
  c4059 : C4059 P
  c4060 : C4060 P
  c4061 : C4061 P
  c4062 : C4062 P
  c4063 : C4063 P
  c4068 : C4068 P
  c4069 : C4069 P
  c4070 : C4070 P
  c4071 : C4071 P
  c4072 : C4072 P
  c4073 : C4073 P
  c4074 : C4074 P
  c4075 : C4075 P
  c4076 : C4076 P
  c4079 : C4079 P
  c4080 : C4080 P
  c4081 : C4081 P
  c4082 : C4082 P
  c4083 : C4083 P
  c4084 : C4084 P
  c4085 : C4085 P
  c4086 : C4086 P
  c4087 : C4087 P
  c4088 : C4088 P

structure D19 (P : Nat → Prop) : Prop where
  c4089 : C4089 P
  c4090 : C4090 P
  c4091 : C4091 P
  c4092 : C4092 P
  c4093 : C4093 P
  c4094 : C4094 P
  c4095 : C4095 P
  c4096 : C4096 P
  c4097 : C4097 P
  c4098 : C4098 P
  c4099 : C4099 P
  c4100 : C4100 P
  c4101 : C4101 P
  c4116 : C4116 P
  c4118 : C4118 P
  c4119 : C4119 P
  c4120 : C4120 P
  c4121 : C4121 P
  c4122 : C4122 P
  c4123 : C4123 P
  c4124 : C4124 P
  c4125 : C4125 P
  c4126 : C4126 P
  c4127 : C4127 P
  c4128 : C4128 P
  c4129 : C4129 P
  c4133 : C4133 P
  c4134 : C4134 P
  c4137 : C4137 P
  c4138 : C4138 P
  c4139 : C4139 P
  c4141 : C4141 P

structure D20 (P : Nat → Prop) : Prop where
  c4142 : C4142 P
  c4148 : C4148 P
  c4161 : C4161 P
  c4162 : C4162 P
  c4176 : C4176 P
  c4179 : C4179 P
  c4188 : C4188 P
end E827Upper.Ordinary.RUP
