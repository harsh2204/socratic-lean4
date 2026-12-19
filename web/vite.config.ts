import { defineConfig } from 'vite'
import react from '@vitejs/plugin-react'

export default defineConfig({
  base: '/socratic-lean4/',
  plugins: [react()],
  server: {
    fs: {
      allow: ['..'],
    },
  },
})
